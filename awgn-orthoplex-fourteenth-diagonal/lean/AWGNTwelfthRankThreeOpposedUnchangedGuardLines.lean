import AWGNTwelfthRankThreeOpposedRemainingGuardLine
import AWGNTwelfthRankThreeOpposedTwoGuardPacket
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1600000 in
theorem RankThreeOpposedTwoGuardPacket.unchanged_rows_remaining_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (d e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) :
    let Tail := fun x : Fin (n+6)→R=>∃ c:R,c≤0 ∧ x=(fun a=>c*v (B.D e) a)
    (dot (v (B.D d)) R0.x=0→Tail R0.x) ∧
    (dot (v (B.D d)) (P.cov k).pk.val=0→Tail (P.cov k).pk.val) ∧
    (∀ j,dot (v (B.D d)) (y j)=0→Tail (y j)) := by
  intro Tail
  let good := fun D=>D∈base
  let C := B.A k
  let p := (P.cov k).pk
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  let inv := fun (t : Nat) (a : Fin B.b)=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D a)) 0
  have iw a : RealConverges (fun t=>inv t a) 0 := B.dz a ▸ P.iw _ (B.dm a)
  have yd a u : dot (v (B.D a)) (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D a)) (fun t=>Z t (B.F u))
      (fun t=>inv t a) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _)) (iw a)
      (P.iv _ (B.dm a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm a) (B.fm u) (B.df a u))
  let U := fun t=>coordinates (fun b=>Z t (C b)) (p.α t)
  let Q := fun t=>orthogonalResidual (fun a=>P.W t (p.p a)) (p.h t) (U t)
  let W := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  have kd a : dot (v (B.D a)) p.val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t (B.D a)) W (fun t=>inv t a)
      K p.weight 0 p.val (v (B.D a)) (covering_simplex_external_relative p _ (B.dm a) (B.da a k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      p.weightL (iw a) (by rw [AwgnFieldToolkit.mul_zero]) p.valL (P.iv _ (B.dm a))
  have yall u a : dot (v (C a)) (y u)=0 := positive_dependency_polar_is_orthogonal (fun a=>v (C a))
    (B.l k) (B.lp k) (B.lz k) (y u)
    (fun a=>projected_polar_from_diverging_anchor (fun t=>Z t (C a)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (C a)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (by simpa only [C,B.az] using P.iw _ (B.am k a))
      (P.iv _ (B.am k a)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.am k a) (B.fm u) (Ne.symm (B.fa u k a)))) a
  have ray := H.remaining_guard_line_after_spend ki kj rank hb qd yl d e de ort dp
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ray R0.x R0.xW R0.xE (R0.xB 0) x (R0.xD e)
  · intro x
    exact ray p.val p.Wval (fun a=>H.pOther a k ki kj) p.Aval x (kd e)
  · intro u x
    exact ray (y u) (fun i=>geom.2.2 _ (B.fm u) _ (yl u) i)
      (fun a=>H.pY a u) (yall u) x (yd e u)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
