import AWGNFullGuardDuoAdvance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 18000000 in
theorem FullGuardDuoState.solve {m n f b : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {Z : Nat→CentroidBlock m→Fin (n+6)→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin (n+6)→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+6)→R}
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (P : FullGuardDuoState (b:=b) fr W0 ω v F y) :
    ∃ k : Nat,0<k ∧ Nonempty (DependentSizedSubtargetWitness k good Z F (f+2)) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases P.routes WL sp iw iv fg fi yl with ok|⟨i,u,uz,u0,up,rel,_,uy,uc⟩
    · exact ⟨2+b,by omega,ok⟩
    have two : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases two i with rfl|rfl
    · obtain ⟨e,lt,⟨Q⟩⟩ := P.advanceLeft WL K0 sp iw iv u uz u0 up rel uy uc
      exact ih e lt Q
    · obtain ⟨e,lt,⟨Q⟩⟩ := P.flip.advanceLeft WL K0 sp iw iv u uz u0 up rel uy uc
      exact ih e lt Q

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
