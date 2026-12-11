import AWGNTwelfthRankThreeOpposedGuardCone
import AWGNTwelfthTwoGuardConeAfterOneSpent

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 1500000 in
theorem TenthOpposedInitialBlendSixResidual.remaining_guard_line_after_spend {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} (H : TenthOpposedInitialBlendSixResidual B i j P y) {k : Fin B.q}
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (d e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d)))
    (x : Fin (n+6)→R) (xW : ∀ a,dot (P.W0 a) x=0)
    (xE : ∀ a,dot (B.opposedProbes i j (P.cov j).pk.val a) x=0)
    (xT : ∀ a,dot (v (B.A k a)) x=0)
    (xD : dot (v (B.D d)) x=0) (xR : dot (v (B.D e)) x≤0) :
    ∃ c:R,c≤0 ∧ x=(fun a=>c*v (B.D e) a) := by
  let V := fun a : Fin 2=>v (B.D (Fin.cast hb.symm a))
  let d₀ := Fin.cast hb d
  let e₀ := Fin.cast hb e
  have uncastD : Fin.cast hb.symm d₀=d := by apply Fin.ext; rfl
  have uncastE : Fin.cast hb.symm e₀=e := by apply Fin.ext; rfl
  have ne : d₀≠e₀ := fun eq=>de (Fin.ext (congrArg (fun a : Fin 2=>a.val) eq))
  have gl a : dot (v (B.D a)) x≤0 := by
    by_cases s : a=d
    · rw [s,xD];exact AwgnFieldToolkit.le_refl
    · have t : a=e := by
        apply Fin.ext
        have c:=a.isLt
        have b:=d.isLt
        have u:=e.isLt
        have ad : a.val≠d.val := fun eq=>s (Fin.ext eq)
        have ed : e.val≠d.val := fun eq=>de (Fin.ext eq.symm)
        omega
      simpa only [t] using xR
  obtain ⟨c,cp,xe,_⟩ := H.guard_plane_cone ki kj rank hb qd yl x xW xE xT gl
  have ort' : dot (V d₀) (V e₀)=0 := by simpa only [V,uncastD,uncastE] using ort
  have dp' : 0<dot (V d₀) (V d₀) := by simpa only [V,uncastD] using dp
  have xd' : dot (V d₀) x=0 := by simpa only [V,uncastD] using xD
  obtain ⟨_,c0,r⟩ := two_guard_negative_cone_after_orthogonal_spent_ray V d₀ e₀ ne ort' dp' c cp x xe xd'
  refine ⟨-(c e₀),by grind only,?_⟩
  rw [r]
  funext a
  simp only [V,uncastE,AwgnFieldToolkit.neg_mul]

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
