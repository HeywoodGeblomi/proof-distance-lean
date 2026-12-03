import Lean
import Statement
import Proof
import ProofB
open Lean Meta Elab Command

/-- Direct constants referenced by the value of a theorem. -/
def directConsts (env : Environment) (n : Name) : NameSet :=
  match env.find? n with
  | some ci => match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants.foldl (·.insert ·) {}
    | none => {}
  | none => {}

/-- Constants of a declaration's *type and value* (for transitive closure through definitions). -/
def declConsts (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let t := ci.type.getUsedConstants
    match ci.value? (allowOpaque := true) with
    | some v => t ++ v.getUsedConstants
    | none => t

/-- Full transitive closure (type+value) from the direct constants of the proof term. Excludes the theorem itself. -/
partial def closure (env : Environment) (start : NameSet) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := start.toList.toArray
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    for m in declConsts env n do
      if !seen.contains m then todo := todo.push m
  return seen

def fmt (s : NameSet) : String :=
  String.intercalate "\n" ((s.toList.map toString).toArray.qsort (· < ·)).toList

/-- Re-add the theorem under a fresh name through the kernel (Lean.addDecl); true iff accepted. Env restored after. -/
def kernelRecheck (n : Name) : CoreM Bool := do
  let env ← getEnv
  match env.find? n with
  | some (.thmInfo t) =>
    try
      Lean.addDecl (Declaration.thmDecl { t with name := n ++ `kernelRecheck })
      setEnv env
      return true
    catch _ => setEnv env; return false
  | _ => return false

elab "#extract " tag:str a:ident b:ident : command => do
  let env ← getEnv
  let (na, nb) := (a.getId, b.getId)
  let some ca := env.find? na | throwError "no {na}"
  let some cb := env.find? nb | throwError "no {nb}"
  let tA := ca.type; let tB := cb.type
  let syn := tA == tB
  let dEq ← liftTermElabM <| Meta.isDefEq tA tB
  let axA := (← liftCoreM <| collectAxioms na)
  let axB := (← liftCoreM <| collectAxioms nb)
  let toS (xs : Array Name) : NameSet := xs.foldl (·.insert ·) {}
  let dA := directConsts env na; let dB := directConsts env nb
  let tcA := closure env dA; let tcB := closure env dB
  let jac (x y : NameSet) : String :=
    let i := x.toList.filter y.contains |>.length
    let u := x.toList.length + y.toList.length - i
    let sd := u - i
    s!"|A|={x.toList.length} |B|={y.toList.length} |A∩B|={i} |A∪B|={u} |AΔB|={sd} jaccard_distance={if u == 0 then 0.0 else 1.0 - i.toFloat / u.toFloat}"
  let onlyA (x y : NameSet) := x.toList.filter (!y.contains ·) |> fun l => fmt (l.foldl (·.insert ·) {})
  let log (s : String) : CommandElabM Unit := logInfo s
  let sets : List (String × NameSet × NameSet) :=
    [("axioms", toS axA, toS axB), ("direct", dA, dB), ("transitive", tcA, tcB)]
  let mut out := s!"### {tag.getString}: A={na} B={nb}\n"
  out := out ++ s!"statement_syntactically_equal={syn} statement_defeq={dEq}\n"
  out := out ++ s!"kernel_recheck A={← liftCoreM (kernelRecheck na)} B={← liftCoreM (kernelRecheck nb)}\n"
  for (nm, x, y) in sets do
    out := out ++ s!"[{nm}] {jac x y}\n"
    out := out ++ s!"[{nm}] only_in_A:\n{onlyA x y}\n[{nm}] only_in_B:\n{onlyA y x}\n"
  out := out ++ s!"[axioms] A = {axA}\n[axioms] B = {axB}\n"
  out := out ++ s!"[direct] A:\n{fmt dA}\n[direct] B:\n{fmt dB}\n"
  log out

#extract "growthTwoToOne" ToyGeodesic.toyTwoTorus_thisGeodesic_growthTwoToOne ToyGeodesicB.growthTwoToOne
#extract "aTie" ToyGeodesic.toyTwoTorus_thisGeodesic_aTie ToyGeodesicB.aTie
#print axioms ToyGeodesic.toyTwoTorus_thisGeodesic_growthTwoToOne
#print axioms ToyGeodesicB.growthTwoToOne
#print axioms ToyGeodesic.toyTwoTorus_thisGeodesic_aTie
#print axioms ToyGeodesicB.aTie
