package soot.jimple.infoflow.river;

import java.util.Collections;
import java.util.HashSet;
import java.util.Set;

import heros.solver.Pair;
import soot.*;
import soot.jimple.AssignStmt;
import soot.jimple.InstanceInvokeExpr;
import soot.jimple.InvokeExpr;
import soot.jimple.Stmt;
import soot.jimple.infoflow.data.AccessPath;
import soot.jimple.infoflow.results.*;
import soot.jimple.infoflow.sourcesSinks.definitions.SourceSinkCondition;
import soot.util.MultiMap;

/**
 * A condition that checks additional data flow to see whether a source or sink
 * is valid or not
 *
 * @author Steven Arzt
 *
 */
public class AdditionalFlowCondition extends SourceSinkCondition {

    private final Set<String> classNamesOnPath;
    private final Set<String> signaturesOnPath;
    private final Set<String> signaturesOnReceiverPath;
    private final Set<String> excludedClassNames;

    private Set<SootMethod> methodsOnPath = null;
    private Set<SootMethod> methodsOnReceiverPath = null;
    private Set<SootClass> classesOnPath = null;
    private Set<SootClass> excludedClasses = null;

    /**
     * Create a new additional flow condition
     *
     * @param classNamesOnPath class names that have to be on the path
     * @param signaturesOnPath signatures that have to be on the path
     * @param signaturesOnReceiverPath signatures that must be on the provenance path of the sink receiver
     * @param excludedClassNames class names of primary sinks that should be filtered without context,
     *                           e.g. ByteArrayOutputStream for OutputStream
     */
    public AdditionalFlowCondition(Set<String> classNamesOnPath, Set<String> signaturesOnPath,
                                   Set<String> signaturesOnReceiverPath, Set<String> excludedClassNames) {
        this.classNamesOnPath = classNamesOnPath;
        this.signaturesOnPath = signaturesOnPath;
        this.signaturesOnReceiverPath = signaturesOnReceiverPath;
        this.excludedClassNames = excludedClassNames;
    }

    public AdditionalFlowCondition(Set<String> classNamesOnPath, Set<String> signaturesOnPath,
                                   Set<String> excludedClassNames) {
        this(classNamesOnPath, signaturesOnPath, Collections.emptySet(), excludedClassNames);
    }

    @Override
    public boolean evaluate(DataFlowResult result, InfoflowResults results) {
        // If we have nothing to check, we accept everything
        if (isEmpty())
            return true;

        MultiMap<ResultSinkInfo, ResultSourceInfo> additionalResults = results.getAdditionalResults();
        if (additionalResults == null || additionalResults.isEmpty())
            return false;

        // Get the connected flows
        final Stmt sinkStmt = result.getSink().getStmt();
        // Shortcut: There won't be a path if the class is excluded anyway
        ensureSootClassesOfExcludedClasses();
        Type baseType = null;
        if (sinkStmt != null && sinkStmt.containsInvokeExpr() && sinkStmt.getInvokeExpr() instanceof InstanceInvokeExpr)
            baseType = ((InstanceInvokeExpr) sinkStmt.getInvokeExpr()).getBase().getType();
        else if (result.getSource() != null && result.getSource().getAccessPath() != null)
            baseType = result.getSource().getAccessPath().getBaseType();
        if (baseType != null && this.classMatches(baseType.toString(), excludedClasses))
            return false;

        // Because we injected the taint in the SecondaryFlowGenerator with a SecondarySinkDefinition,
        // if there is a flow containing the sink, it is always also in the MultiMap.
        Pair<Set<String>, Set<String>> flows = getSignaturesAndClassNamesReachedFromSink(additionalResults, sinkStmt);
        ensureSootMethodsOnPath();
        boolean sigMatch = signaturesOnPath == null || signaturesOnPath.isEmpty()
                || flows.getO1().stream().anyMatch(this::signatureMatches);
        ensureSootClassesOnPath();
        boolean classMatch = classesOnPath == null || classesOnPath.isEmpty()
                || flows.getO2().stream().anyMatch(c -> this.classMatches(c, classesOnPath));
        boolean receiverMatch = receiverSignaturesMatch(additionalResults, sinkStmt);

        return sigMatch && classMatch && receiverMatch;
    }

    private boolean signatureMatches(String sig) {
        return signatureMatches(sig, methodsOnPath);
    }

    private boolean signatureMatches(String sig, Set<SootMethod> methodsToMatch) {
        SootMethod sm = Scene.v().grabMethod(sig);
        if (sm == null)
            return false;

        if (methodsToMatch.contains(sm))
            return true;

        for (SootClass ifc : sm.getDeclaringClass().getInterfaces()) {
            SootMethod superMethod = ifc.getMethodUnsafe(sm.getSubSignature());
            if (superMethod != null && methodsToMatch.contains(superMethod))
                return true;
        }

        SootClass superClass = sm.getDeclaringClass().getSuperclassUnsafe();
        while (superClass != null) {
            SootMethod superMethod = superClass.getMethodUnsafe(sm.getSubSignature());
            if (superMethod != null && methodsToMatch.contains(superMethod))
                return true;
            superClass = superClass.getSuperclassUnsafe();
        }

        return false;
    }

    private boolean receiverSignaturesMatch(MultiMap<ResultSinkInfo, ResultSourceInfo> additionalResults,
                                            Stmt primarySinkStmt) {
        if (signaturesOnReceiverPath == null || signaturesOnReceiverPath.isEmpty())
            return true;

        ensureSootMethodsOnReceiverPath();
        for (ResultSinkInfo secondarySinkInfo : additionalResults.keySet()) {
            for (ResultSourceInfo secondarySourceInfo : additionalResults.get(secondarySinkInfo)) {
                if (secondarySourceInfo.getStmt() != primarySinkStmt
                        || !(secondarySourceInfo.getDefinition() instanceof ConditionalSecondarySourceDefinition))
                    continue;

                Stmt[] path = secondarySourceInfo.getPath();
                AccessPath[] pathAPs = secondarySourceInfo.getPathAccessPaths();
                if (path == null || pathAPs == null)
                    continue;

                int length = Math.min(path.length, pathAPs.length);
                for (int i = 0; i < length; i++) {
                    Stmt stmt = path[i];
                    if (!(stmt instanceof AssignStmt) || !stmt.containsInvokeExpr())
                        continue;

                    InvokeExpr invokeExpr = stmt.getInvokeExpr();
                    if (!signatureMatches(invokeExpr.getMethod().getSignature(), methodsOnReceiverPath))
                        continue;

                    AccessPath pathAP = pathAPs[i];
                    Value taintedValue = pathAP == null ? null : pathAP.getPlainValue();
                    Value leftOp = ((AssignStmt) stmt).getLeftOp();
                    if (taintedValue != null && leftOp.equivTo(taintedValue))
                        return true;
                }
            }
        }
        return false;
    }


    private boolean classMatches(String sig, Set<SootClass> classes) {
        SootClass sc = Scene.v().getSootClassUnsafe(sig);
        if (sc == null)
            return false;

        if (classes.contains(sc))
            return true;

        for (SootClass ifc : sc.getInterfaces())
            if (classes.contains(ifc))
                return true;

        SootClass superClass = sc.getSuperclassUnsafe();
        while (superClass != null) {
            if (classes.contains(superClass))
                return true;
            superClass = superClass.getSuperclassUnsafe();
        }

        return false;
    }

    @Override
    public Set<SootMethod> getReferencedMethods() {
        ensureSootMethodsOnPath();
        ensureSootMethodsOnReceiverPath();
        Set<SootMethod> referencedMethods = new HashSet<>(methodsOnPath);
        referencedMethods.addAll(methodsOnReceiverPath);
        return referencedMethods;
    }

    @Override
    public Set<SootClass> getReferencedClasses() {
        ensureSootClassesOnPath();
        return classesOnPath;
    }

    @Override
    public Set<SootClass> getExcludedClasses() {
        ensureSootClassesOfExcludedClasses();
        return excludedClasses;
    }

    /**
     * Return the signatures that should be on the path
     *
     * @return unmodifiable set of signatures
     */
    public Set<String> getSignaturesOnPath() {
        return Collections.unmodifiableSet(signaturesOnPath);
    }

    public Set<String> getSignaturesOnReceiverPath() {
        return Collections.unmodifiableSet(signaturesOnReceiverPath);
    }

    /**
     * Return the class names that should be on the path
     *
     * @return unmodifiable set of class names
     */
    public Set<String> getClassNamesOnPath() {
        return Collections.unmodifiableSet(classNamesOnPath);
    }

    /**
     * Return the excluded class names
     *
     * @return unmodifiable set of excluded class names
     */
    public Set<String> getExcludedClassNames() {
        return Collections.unmodifiableSet(excludedClassNames);
    }

    /**
     * Ensures that the set of Soot methods on the data flow path has been
     * initialized
     */
    private void ensureSootMethodsOnPath() {
        if (methodsOnPath == null) {
            methodsOnPath = new HashSet<>();
            if (signaturesOnPath != null && !signaturesOnPath.isEmpty()) {
                for (String sig : signaturesOnPath) {
                    SootMethod sm = Scene.v().grabMethod(sig);
                    if (sm != null)
                        methodsOnPath.add(sm);
                }
            }
        }
    }

    private void ensureSootMethodsOnReceiverPath() {
        if (methodsOnReceiverPath == null) {
            methodsOnReceiverPath = new HashSet<>();
            if (signaturesOnReceiverPath != null && !signaturesOnReceiverPath.isEmpty()) {
                for (String sig : signaturesOnReceiverPath) {
                    SootMethod sm = Scene.v().grabMethod(sig);
                    if (sm != null)
                        methodsOnReceiverPath.add(sm);
                }
            }
        }
    }

    /**
     * Ensures that the set of Soot classeson the data flow path has been
     * initialized
     */
    private void ensureSootClassesOnPath() {
        if (classesOnPath == null)
            classesOnPath = resolveSootClassesToSet(classNamesOnPath);
    }

    /**
     * Ensures that the set of excluded classes for the condition
     */
    private void ensureSootClassesOfExcludedClasses() {
        if (excludedClasses == null)
            excludedClasses = resolveSootClassesToSet(excludedClassNames);
    }

    private Set<SootClass> resolveSootClassesToSet(Set<String> classNameSet) {
        Set<SootClass> resolved = new HashSet<>();
        if (classNameSet != null && !classNameSet.isEmpty()) {
            for (String className : classNameSet) {
                SootClass sc = Scene.v().getSootClassUnsafe(className);
                if (sc != null)
                    resolved.add(sc);
            }
        }
        return resolved;
    }

    /**
     * Retrieves the signatures and classes that can be reached from the primary sink/secondary source
     *
     * @param additionalResults MultiMap containing the additional results
     * @param primarySinkStmt Sink of interest
     * @return A list of all callee signatures and a list of declaring classes on the path from the sink on
     */
    private Pair<Set<String>, Set<String>>
    getSignaturesAndClassNamesReachedFromSink(MultiMap<ResultSinkInfo, ResultSourceInfo> additionalResults,
                                              Stmt primarySinkStmt) {
        Set<String> sigSet = new HashSet<>();
        Set<String> classSet = new HashSet<>();

        for (ResultSinkInfo secondarySinkInfo : additionalResults.keySet()) {
                for (ResultSourceInfo secondarySourceInfo : additionalResults.get(secondarySinkInfo)) {
                    // Match secondary source with primary sink of interest
                    if (secondarySourceInfo.getStmt() == primarySinkStmt
                            && secondarySourceInfo.getDefinition() instanceof ConditionalSecondarySourceDefinition) {
                        if (secondarySourceInfo.getPath() == null) {
                        // Fall back if path reconstruction is not enabled
                        SootMethod callee = secondarySinkInfo.getStmt().getInvokeExpr().getMethod();
                        sigSet.add(callee.getSignature());
                        classSet.add(callee.getDeclaringClass().getName());
                    } else {
                        Stmt[] path = secondarySourceInfo.getPath();
                        for (Stmt stmt : path) {
                            if (stmt.containsInvokeExpr()) {
                                // Register all calls on the path
                                SootMethod callee = stmt.getInvokeExpr().getMethod();
                                sigSet.add(callee.getSignature());
                                classSet.add(callee.getDeclaringClass().getName());
                            }
                        }
                    }
                }
            }
        }
        return new Pair<>(sigSet, classSet);
    }

    /**
     * Gets whether this flow condition is empty, i.e., has nothing to check for
     *
     * @return True if this flow condition is empty, false otherwise
     */
    public boolean isEmpty() {
        return (classNamesOnPath == null || classNamesOnPath.isEmpty())
                && (signaturesOnPath == null || signaturesOnPath.isEmpty())
                && (signaturesOnReceiverPath == null || signaturesOnReceiverPath.isEmpty());
    }

    @Override
    public int hashCode() {
        final int prime = 31;
        int result = 1;
        result = prime * result + ((classNamesOnPath == null) ? 0 : classNamesOnPath.hashCode());
        result = prime * result + ((signaturesOnPath == null) ? 0 : signaturesOnPath.hashCode());
        result = prime * result + ((signaturesOnReceiverPath == null) ? 0 : signaturesOnReceiverPath.hashCode());
        result = prime * result + ((excludedClassNames == null) ? 0 : excludedClassNames.hashCode());
        return result;
    }

    @Override
    public boolean equals(Object obj) {
        if (this == obj)
            return true;
        if (obj == null)
            return false;
        if (getClass() != obj.getClass())
            return false;
        AdditionalFlowCondition other = (AdditionalFlowCondition) obj;
        if (classNamesOnPath == null) {
            if (other.classNamesOnPath != null)
                return false;
        } else if (!classNamesOnPath.equals(other.classNamesOnPath))
            return false;
        if (signaturesOnPath == null) {
            if (other.signaturesOnPath != null)
                return false;
        } else if (!signaturesOnPath.equals(other.signaturesOnPath))
            return false;
        if (signaturesOnReceiverPath == null) {
            if (other.signaturesOnReceiverPath != null)
                return false;
        } else if (!signaturesOnReceiverPath.equals(other.signaturesOnReceiverPath))
            return false;
        if (excludedClassNames == null) {
            if (other.excludedClassNames != null)
                return false;
        } else if (!excludedClassNames.equals(other.excludedClassNames))
            return false;
        return true;
    }

    @Override
    public String toString() {
        return "AdditionalFlowCondition: " +
                "classNamesOnPath=" + classNamesOnPath +
                ", signaturesOnPath=" + signaturesOnPath +
                ", signaturesOnReceiverPath=" + signaturesOnReceiverPath +
                ", excludedClasses=" + excludedClassNames;
    }
}
