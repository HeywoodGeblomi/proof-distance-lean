import Statement
/-! Proof B. ADDED BY US (not in HeywoodGeblomi/a-to-ratio-lean). A genuinely different proof of the same two
statements as upstream `Proof.lean` (Proof A): instead of `unfold; decide` (elaborator-evaluated `Decidable` instance,
then kernel re-check), it uses `decide +kernel`, which has the kernel evaluate the `Decidable` instance directly. -/
namespace ToyGeodesicB

theorem growthTwoToOne : ToyGeodesic.ToyTwoTorus_ThisGeodesic_GrowthTwoToOne := by
  unfold ToyGeodesic.ToyTwoTorus_ThisGeodesic_GrowthTwoToOne ToyGeodesic.Z3.Gt ToyGeodesic.Z3.Pos
  decide +kernel

theorem aTie : ToyGeodesic.ToyTwoTorus_ThisGeodesic_ATie := by
  unfold ToyGeodesic.ToyTwoTorus_ThisGeodesic_ATie
  decide +kernel

end ToyGeodesicB
