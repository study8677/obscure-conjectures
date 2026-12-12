import AWGNFourteenthCalibratedMixedPairReblend

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FirstMixedGuardFamilyPacketSeven.opposed_retained_pair_exterior_orthogonal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j₀ : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j₀ d P y} {I₀ : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I₀) (j k : Fin B.q) (ki : k≠i) (jk : j≠k)
    (e : Fin B.b) (ed : e≠d)
    (wz : R0.Ω=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (op : ∀ a,R0.x a+r*(P.cov j).pk.val a=0)
    (sp : ∀ t,0<s t) (yl : ∀ a j,RealConverges (fun t=>Z t (B.F a) j) (y a j)) :
    dot (P.cov j).pk.val (v (B.D e))=0 ∧ dot (P.cov j).pk.val (P.cov k).pk.val=0 ∧
    (∀ a,dot (P.cov j).pk.val (y a)=0) ∧
    dot (v (B.D e)) (P.cov k).pk.val≤0 ∧ (∀ a,dot (v (B.D e)) (y a)≤0) := by
  let τ := fun t=>H.stage.σ (R0.σ t)
  have ts := strict_steps_compose_sequences H.stage.σ R0.σ H.stage.ss R0.ss
  let lim := fun (U : Nat→R) (x : R) (h : RealConverges U x)=>limit_along_strict_steps U x h τ ts
  let A := B.activatesOneSites i d
  let q := fun u=>(P.cov u).pk
  let p := fun u=>(q u).rebase τ ts
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (H.stage.θ (R0.σ t))
  let Pr := fun t=>orthogonalResidual (fun i=>P.W (τ t) (R0.head.p i)) (R0.head.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let V := fun t k=>coordinates (fun a=>Z (τ t) (B.A k a)) ((q k).α (τ t))
  let Rk := fun t k=>orthogonalResidual (fun i=>P.W (τ t) ((q k).p i)) ((q k).h (τ t)) (V t k)
  let wk := fun t k=>compactSiteWeight (fun _ : Fin 1=>Rk t k) 0
  let D := B.D e
  let g := fun (t : Nat)=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have dg : RealConverges g 0 := B.dz e ▸ P.iw _ (B.dm e)
  have da : ∀ a,D≠A a :=
    Fin.addCases (motive:=fun a=>D≠A a)
      (fun a=>by simpa only [A,D,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da e i a)
      (fun _=>by simpa only [A,D,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using (fun eq=>ed (B.di eq)))
  have kd a b : B.A k a≠A b := Fin.addCases (motive:=fun b=>B.A k a≠A b)
    (fun a'=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.dis k i ki a a')
    (fun _=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d k a)) b
  have QD u : dot (q u).val (v D)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Rk t u) (fun t=>Z (τ t) D) (fun t=>wk t u)
      (fun t=>g (τ t)) K (q u).weight 0 (q u).val (v D)
      (covering_simplex_external_relative (p u) _ (B.dm e) (B.da e u))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (lim _ _ (q u).weightL) (lim _ _ dg) (by rw [AwgnFieldToolkit.mul_zero])
      (fun j=>lim _ _ ((q u).valL j)) (fun j=>lim _ _ (P.iv _ (B.dm e) j))
  have yh a : dot R0.x (y a)≤0 :=
    normalized_relative_pair_score_nonpositive _ Pr (fun t=>Z (τ t) (B.F a)) w (fun _=>1) K 0 1 R0.x (y a)
      (R0.head.external_relative _ (B.fm a) (H.fdis a))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (wz ▸ R0.wL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) R0.xL
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using lim _ _ (yl a j))
  have yj a : dot (q j).val (y a)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Rk t j) (fun t=>Z (τ t) (B.F a))
      (fun t=>wk t j) (fun _=>1) K 0 1 (q j).val (y a)
      (covering_simplex_external_relative (p j) _ (B.fm a) (B.fa a j))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (lim _ _ (jz ▸ (q j).weightL)) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (fun u=>lim _ _ ((q j).valL u))
      (fun u=>by simpa only [Lean.Grind.Semiring.one_mul] using lim _ _ (yl a u))
  have jk' : dot (q j).val (q k).val≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Rk t j) (fun t=>Rk t k)
      (fun t=>wk t j) (fun t=>wk t k) K 0 (q k).weight (q j).val (q k).val
      (covering_simplex_relative_cross (p j) (p k) (B.am k) (B.dis k j (Ne.symm jk))
        (physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.S P.G τ ts P.frame).2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (lim _ _ (jz ▸ (q j).weightL)) (lim _ _ (q k).weightL) (by rw [AwgnFieldToolkit.zero_mul])
      (fun u=>lim _ _ ((q j).valL u)) (fun u=>lim _ _ ((q k).valL u))
  have hk' : dot R0.x (q k).val≤0 :=
    normalized_relative_pair_score_nonpositive _ Pr (fun t=>Rk t k) w (fun t=>wk t k) K 0 (q k).weight R0.x (q k).val
      (two_prepared_blocks_relative_score (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o (fun D=>D∈base)
        (fun t=>s (τ t)) (fun t=>sp (τ t)) K P.S A (B.A k) (B.am k) kd (fun t=>H.stage.θ (R0.σ t))
        (fun t=>(q k).α (τ t)) (fun t a=>le_of_lt ((q k).ap (τ t) a)) (fun t=>(q k).am (τ t))
        R0.head ((p k).asPrepared (fun t=>sp (τ t))))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (wz ▸ R0.wL) (lim _ _ (q k).weightL) (by rw [AwgnFieldToolkit.zero_mul])
      R0.xL (fun u=>lim _ _ ((q k).valL u))
  have dqh : dot R0.x (v D)≤0 := by rw [dot_comm]; exact (R0.toHistorical).polar D (B.dm e) da (B.dz e)
  have yd a : dot (v D) (y a)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t D) (fun t=>Z t (B.F a)) g _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) dg (P.iv _ (B.dm e)) (yl a)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm e) (B.fm a) (B.df e a))
  have force x (a : dot R0.x x≤0) (b : dot (q j).val x≤0) : dot (q j).val x=0 := by
    have ex : R0.x=(fun u=>(-r)*(q j).val u) := funext (fun u=>by have H:=op u;dsimp [q];grind only)
    rw [ex,dot_scale_left_real] at a
    have n : r*(-dot (q j).val x)≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (q j).val x)=(-r)*dot (q j).val x from by grind only]
    have h := positive_scale_le_cancel rp n
    grind only
  refine ⟨force _ dqh (QD j),force _ hk' jk',fun a=>force _ (yh a) (yj a),?_,yd⟩
  rw [dot_comm]
  exact QD k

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
