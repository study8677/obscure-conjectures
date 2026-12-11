import AWGNTwelfthFirstMixedGuardHeadHistory

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem FirstMixedGuardFamilyPacket.head_second_guard_orthogonal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I) (ni : ∀ u,I u≠i)
    (e : Fin B.b) (z : R0.Ω=0) (r : R) (rp : 0<r)
    (op : ∀ a,R0.x a+r*v (B.D e) a=0)
    (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    (∀ u,dot (v (B.D e)) (P.cov (I u)).pk.val=0) ∧ (∀ u,dot (v (B.D e)) (y u)=0) := by
  let τ := fun t=>H.stage.σ (R0.σ t)
  have ts := strict_steps_compose_sequences H.stage.σ R0.σ H.stage.ss R0.ss
  let L := fun (U : Nat→R) (x : R) (h : RealConverges U x)=>limit_along_strict_steps U x h τ ts
  let C := B.activatesOneSites i d
  let D := B.D e
  let p := fun u=>(P.cov (I u)).pk
  let Pk := fun u=>(p u).rebase τ ts
  let U := fun t=>coordinates (fun u=>Z (τ t) (C u)) (H.stage.θ (R0.σ t))
  let Q := fun t=>orthogonalResidual (fun j=>P.W (τ t) (R0.head.p j)) (R0.head.hp t) (U t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let Uc := fun t u=>coordinates (fun j=>Z (τ t) (B.A (I u) j)) ((p u).α (τ t))
  let Qc := fun t u=>orthogonalResidual (fun j=>P.W (τ t) ((p u).p j)) ((p u).h (τ t)) (Uc t u)
  let w := fun t u=>compactSiteWeight (fun _ : Fin 1=>Qc t u) 0
  let g := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have gz : RealConverges g 0 := B.dz e ▸ P.iw _ (B.dm e)
  have ca u k l : B.A (I u) k≠C l := Fin.addCases (motive:=fun l=>B.A (I u) k≠C l)
    (fun a=>by simpa only [C,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.dis (I u) i (ni u) k a)
    (fun _=>by simpa only [C,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d (I u) k)) l
  have cmb u : dot R0.x (p u).val≤0 :=
    normalized_relative_pair_score_nonpositive _ Q (fun t=>Qc t u) q (fun t=>w t u) K 0 (p u).weight R0.x (p u).val
      (two_prepared_blocks_relative_score (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o (fun D=>D∈base)
        (fun t=>s (τ t)) (fun t=>sp (τ t)) K P.S C (B.A (I u)) (B.am (I u)) (ca u)
        (fun t=>H.stage.θ (R0.σ t)) (fun t=>(p u).α (τ t)) (fun t a=>le_of_lt ((p u).ap (τ t) a))
        (fun t=>(p u).am (τ t)) R0.head ((Pk u).asPrepared (fun t=>sp (τ t))))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (z ▸ R0.wL) (L _ _ (p u).weightL) (by rw [AwgnFieldToolkit.zero_mul]) R0.xL (fun j=>L _ _ ((p u).valL j))
  have gd u : dot (v D) (p u).val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Qc t u) (fun t=>Z (τ t) D) (fun t=>w t u)
      (fun t=>g (τ t)) K (p u).weight 0 (p u).val (v D)
      (covering_simplex_external_relative (Pk u) D (B.dm e) (B.da e (I u)))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (L _ _ (p u).weightL) (L _ _ gz) (by rw [AwgnFieldToolkit.mul_zero])
      (fun a=>L _ _ ((p u).valL a)) (fun a=>L _ _ (P.iv _ (B.dm e) a))
  have fy u : dot R0.x (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _ Q (fun t=>Z (τ t) (B.F u)) q (fun _=>1) K 0 1 R0.x (y u)
      (R0.head.external_relative _ (B.fm u) (H.fdis u))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only) (z ▸ R0.wL) (limit_const 1)
      (by rw [AwgnFieldToolkit.zero_mul]) R0.xL
      (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using L _ _ (yl u a))
  have gy u : dot (v D) (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (B.F u)) g _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) gz (P.iv _ (B.dm e)) (yl u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm e) (B.fm u) (B.df e u))
  have force x (p : dot R0.x x≤0) (q : dot (v D) x≤0) : dot (v D) x=0 := by
    have e : R0.x=(fun a=>(-r)*v D a) := funext (fun a=>by have E:=op a;dsimp [D];grind only)
    rw [e,dot_scale_left_real] at p
    have l : r*(-dot (v D) x)≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (v D) x)=(-r)*dot (v D) x from by grind only]
    have g := positive_scale_le_cancel rp l
    grind only
  exact ⟨fun u=>force _ (cmb u) (gd u),fun u=>force _ (fy u) (gy u)⟩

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
