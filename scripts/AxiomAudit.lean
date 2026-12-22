module

public import GorensteinSymmetry
public import Solution

/-! Axiom report for the main theorem and its last steps.
Run with `python3 scripts/audit_axioms.py`. -/

@[expose] public section

#print axioms GorensteinSymmetry.Challenge.allFieldsRefutation
#print axioms GorensteinSymmetry.allFieldsRefutation
#print axioms GorensteinSymmetry.Part5.hasCounterexample_of_part4Output
#print axioms GorensteinSymmetry.Part4.nonempty_part4Output_of_corrSystem
#print axioms GorensteinSymmetry.Part4.corrSystem
#print axioms GorensteinSymmetry.Part4.exists_step
#print axioms GorensteinSymmetry.Part4.thetaStep
#print axioms GorensteinSymmetry.Part4.cylState
#print axioms GorensteinSymmetry.Part4.exists_distTriang_of_strict
#print axioms GorensteinSymmetry.Part4.exists_strict_target
#print axioms GorensteinSymmetry.Part4.exists_strict_of_qFactor
#print axioms GorensteinSymmetry.Part4.nonempty_part4Output
#print axioms GorensteinSymmetry.Part23.relationBlockData_nonempty
