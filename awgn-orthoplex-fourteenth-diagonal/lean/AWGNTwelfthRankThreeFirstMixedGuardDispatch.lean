import AWGNTwelfthFirstMixedGuardFamilyRoutes
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNOmitFamilyIndex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent finSum)
open AwgnBisection (StrictSteps)

private theorem first_mixed_independent_guard_positive_square {b d : Nat}
    (V : Fin b→Fin d→R) (VI : CoordinateIndependent V) (a : Fin b) : 0<dot (V a) (V a) := by
  classical
  have nonneg := AwgnFieldProjection.dot_self_nonneg (V a)
  apply Classical.byContradiction
  intro no
  have z := AwgnFieldProjection.dot_self_eq_zero (V a) (by grind only)
  let c : Fin b→R := fun j=>if j=a then 1 else 0
  have C l : coordinates V c l=0 := by
    change finSum (fun j=>c j*V j l)=0
    have e : (fun j=>c j*V j l)=(fun _=>0) := by
      funext j
      by_cases e : j=a
      · subst j;rw [z l,AwgnFieldToolkit.mul_zero]
      · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
    rw [e,AwgnFieldProjection.finSum_zero]
  have D := VI c C a
  simp only [c,ite_true] at D
  grind only

set_option maxHeartbeats 14000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_initial_mixed_guard_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (hq : B.q=3) (hb : B.b=2) (d : Fin B.b)
    (rank : ∀ i j k,i≠j→i≠k→j≠k→(B.k i+B.k j)+B.k k=3)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i : Fin B.q) (iz : (P.cov i).pk.weight=0) (op : PositivePairCancellation (P.cov i).pk.val (v (B.D d)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    ∃ (e : Fin B.b) (I : Fin 2→Fin B.q)
      (H : LowOneGuardInitialActivationSixResidual B i (I 0) d P y)
      (R0 : FirstMixedGuardFamilyPacket H I),
      e≠d ∧ dot (v (B.D d)) (v (B.D e))=0 ∧ Function.Injective I ∧ (∀ k,I k≠i) ∧
      B.k i+(B.k (I 0)+B.k (I 1))=3 ∧ R0.remainingGuardCircuit e := by
  obtain ⟨a,b,ap,bp,rel⟩ := op
  let r₀ := b/a
  have r₀p : 0<r₀ := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  have cancel u : (P.cov i).pk.val u+r₀*v (B.D d) u=0 := by
    have J := awgn_normalize_quad a b 0 0 ((P.cov i).pk.val u) (v (B.D d) u) 0 0 ap
      (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel u)
    simpa only [r₀,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using J
  let i₀ := Fin.cast hq i
  let k₀ := omitFamilyIndex i₀
  let I : Fin 2→Fin B.q := fun u=>Fin.cast hq.symm (k₀ u)
  have ii : Function.Injective I := fun u v e=>omitFamilyIndex_inj i₀
    (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
  have ni u : I u≠i := fun e=>omitFamilyIndex_not i₀ u (Fin.ext (congrArg (fun u : Fin B.q=>u.val) e))
  have rank2 (a b : Fin 2) (ne : a≠b) : B.k i+(B.k (I a)+B.k (I b))=3 := by
    have R := rank i (I a) (I b) (Ne.symm (ni a)) (Ne.symm (ni b)) (fun e=>ne (ii e))
    omega
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i (I 0) (Ne.symm (ni 0)) d P iz r₀ r₀p cancel K0 sp y yl
  let col := Fin.natAdd (B.k i) (0:Fin 1)
  have guardOr u : dot (v (B.D d)) (P.cov (I u)).pk.val=0 := by
    obtain ⟨J⟩ := B.low_one_guard_initial_activation i (I u) (Ne.symm (ni u)) d P iz r₀ r₀p cancel K0 sp y yl
    simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,AwgnFieldProjection.joinVectors,Fin.addCases_right] using J.pJ col
  have guardY u : dot (v (B.D d)) (y u)=0 := by
    simpa only [col,TenthLowFamilyLabelsSixResidual.activatesOneProbes,AwgnFieldProjection.joinVectors,Fin.addCases_right] using H.pY col u

  let e := Fin.cast hb.symm (omitFamilyIndex (Fin.cast hb d) (0:Fin 1))
  have ed : e≠d := fun eq=>omitFamilyIndex_not (Fin.cast hb d) 0
    (Fin.ext (congrArg (fun u : Fin B.b=>u.val) eq))
  let p := (P.cov i).pk
  let U := fun t=>coordinates (fun u=>Z t (B.A i u)) (p.α t)
  let Q := fun t=>orthogonalResidual (fun u=>P.W t (p.p u)) (p.h t) (U t)
  let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  let iw := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D e)) 0
  have L : dot p.val (v (B.D e))≤0 :=
    normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t (B.D e)) wt iw K
      0 0 p.val (v (B.D e))
      (covering_simplex_external_relative p _ (B.dm e) (B.da e i))
      (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (iz ▸ p.weightL) (B.dz e ▸ P.iw _ (B.dm e)) (by rw [AwgnFieldToolkit.zero_mul])
      p.valL (P.iv _ (B.dm e))
  have de : dot (v (B.D d)) (v (B.D e))=0 := by
    have eq : p.val=(fun u=>(-r₀)*v (B.D d) u) := by
      funext u
      have C := cancel u
      grind only
    rw [eq,dot_scale_left_real] at L
    have S : r₀*(-dot (v (B.D d)) (v (B.D e)))≤r₀*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r₀*(-dot (v (B.D d)) (v (B.D e)))=
        (-r₀)*dot (v (B.D d)) (v (B.D e)) from by grind only]
    have C := positive_scale_le_cancel r₀p S
    have T := B.doff d e (Ne.symm ed)
    grind only
  have dp := first_mixed_independent_guard_positive_square (fun j=>v (B.D j)) B.dd e
  obtain ⟨R0⟩ := H.first_mixed_guard_family_packet I ni sp
  have rk := rank2 0 1 (by decide)
  rcases R0.remaining_guard_plane_routes ii ni rk e ed de dp guardOr guardY sp yl with ok|rest
  · exact Or.inl ok
  · exact Or.inr ⟨e,I,H,R0,ed,de,ii,ni,rk,rest⟩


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
