-- Run: lake env lean scripts/print_kernel_axioms.lean
-- Prints the axioms used by Proof A (upstream) and Proof B.
import Proof
import ProofB

#print axioms ToyGeodesic.toyTwoTorus_thisGeodesic_growthTwoToOne
#print axioms ToyGeodesic.toyTwoTorus_thisGeodesic_aTie
#print axioms ToyGeodesicB.growthTwoToOne
#print axioms ToyGeodesicB.aTie
