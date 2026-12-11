import AWGNPhysicalRescaledInactiveBoundaryTransfer
import AWGNPairRegularVirtualPhysicalCoefficient

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel le_trans)

set_option maxHeartbeats 9800000 in
theorem physical_regular_boundary_from_owner_labels {m n d a k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ab : ∀ i j,A i≠B j)
    (s eps κ : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ε0 : ∀ t,0≤eps t) (εL : RealConverges eps 0)
    (F : CentroidBlock m) (fg : good F) (fa : ∀ i,F≠A i) (f : Fin d→R)
    (fl : ∀ j,RealConverges (fun t=>Z t F j) (f j))
    (θ : Nat→Fin a→R) (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (zL : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0) 0)
    (xInf : Fin d→R) (yInf : Fin k→Fin d→R) (L : R) (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L)
    (M : R) (M0 : 0≤M) (covers : ∀ t i,(∀ j,o i≠A j)→(∀ j,o i≠B j)→centroidRawProfile (Z t (o i))≤M) :
    let hw := fr.2.2.2.2.2.2.2.1
    let oa := fun i=>virtualOwnerTag A (o i)
    let ob := fun i=>virtualOwnerTag B (o i)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (B i)) 0
    let U := fun t=>coordinates (fun j=>Z t (A j)) (θ t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ j,RealConverges (fun t=>κ t*P t j) (xInf j)) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (yInf i j)) →
    (∀ t i j,ob i=none→oa i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,ob i=none→oa i=none→realAbs (x t i)≤eps t) →
    ∃ J : Nat,
      (∀ i,RealConverges (fun t=>κ (t+J)*z (t+J) i*(K-dot (U (t+J)) (Z (t+J) (B i))))
        (-(dot xInf (yInf i)))) ∧
      (∀ i,dot xInf (yInf i)≤0) ∧
      ∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
        ∀ t,realAbs (κ (t+J)*(dot (U (t+J)) (Z (t+J) F)-
          dot (P (t+J)) (orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) F))))≤
          e t*(κ (t+J)*(K-dot (U (t+J)) (Z (t+J) F)))+h t := by
  intro hw oa ob z U P x pL yL ox fx
  have sh i := fr.1 (o i) (fr.2.2.2.2.2.2.1 i)
  let N := fun t E=>centroidRawProfile (Z t E)
  let b := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (o i)) 0
  have bp t i : 0<b t i := compact_weight_positive _ _
  have zp t i : 0<z t i := compact_weight_positive _ _
  have bn t i : 1/b t i=N t (o i) := by
    have M : b t i*N t (o i)=1 := compact_weight_profile_mass _ _
    have D := div_mul_cancel (a:=1) (show b t i≠0 by have P:=bp t i;grind only)
    have E := congrArg (fun x:R=>x*(1/b t i)) M
    grind only
  have zn t i : 1/z t i=N t (B i) := by
    have M : z t i*N t (B i)=1 := compact_weight_profile_mass _ _
    have D := div_mul_cancel (a:=1) (show z t i≠0 by have P:=zp t i;grind only)
    have E := congrArg (fun x:R=>x*(1/z t i)) M
    grind only
  have bl i : RealConverges (fun t=>s t/b t i) 0 := by
    have E t : s t/b t i=s t*N t (o i) := by have H:=bn t i;grind only
    simpa only [E,N] using sh i
  have zs i : RealConverges (fun t=>s t/z t i) 0 := by
    have E t : s t/z t i=s t*N t (B i) := by have H:=zn t i;grind only
    simpa only [E,N] using fr.1 _ (bg i)
  have labelA i j (e : oa i=some j) : o i=A j := virtual_owner_some_label _ _ _ e
  have labelB i j (e : ob i=some j) : o i=B j := virtual_owner_some_label _ _ _ e
  have free t i (eb : ob i=none) (ea : oa i=none) : N t (o i)≤M :=
    covers t i (virtual_owner_none_outside _ _ ea) (virtual_owner_none_outside _ _ eb)
  obtain ⟨Smax,Sp,Sb⟩ := dual_global_positive_bound_of_convergence _ _ sL
  obtain ⟨D,Dp,Db⟩ := moving_owner_finite_receiver_uniform_dot W W0 (fun t=>Z t F) f WL fl
  let C := H+Q+S+G+M+Q*Smax*M
  have H0 := fr.2.2.1
  have Q0 := fr.2.2.2.1
  have S0 := fr.2.2.2.2.1
  have G0 := fr.2.2.2.2.2.1
  have c0 : 0≤C := by
    have J := mul_nonneg (mul_nonneg Q0 (le_of_lt Sp)) M0
    dsimp [C];grind only
  have HC : H≤C := by have J:=mul_nonneg (mul_nonneg Q0 (le_of_lt Sp)) M0;dsimp [C];grind only
  have QC : Q≤C := by have J:=mul_nonneg (mul_nonneg Q0 (le_of_lt Sp)) M0;dsimp [C];grind only
  have SC : S≤C := by have J:=mul_nonneg (mul_nonneg Q0 (le_of_lt Sp)) M0;dsimp [C];grind only
  have GC : G≤C := by have J:=mul_nonneg (mul_nonneg Q0 (le_of_lt Sp)) M0;dsimp [C];grind only
  have MC : M≤C := by have J:=mul_nonneg (mul_nonneg Q0 (le_of_lt Sp)) M0;dsimp [C];grind only
  have FC : Q*Smax*M≤C := by dsimp [C];grind only
  have n0 t D : 0≤N t D := centroid_raw_profile_nonneg _
  have sq t : 0≤s t*s t := mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))
  have large t : s t≤Smax := le_trans (realAbs_bounds _).2.2 (Sb t)
  have frame := fr
  obtain ⟨_,_,_,_,_,_,og,_,_,_,_,gc,xc,_,gs,xs,cap⟩ := frame
  have gap t A B (ag : good A) (bg : good B) (ne : A≠B) : 0≤K-dot (Z t A) (Z t B) := by
    have H := cap t A B ag bg ne
    grind only
  apply physical_rescaled_inactive_boundary_transfer W hw (fun t i=>Z t (A i)) (fun t i=>Z t (B i)) oa ob θ
    b z s eps K C sp sL ε0 εL c0 bp zp bl θ0 θ1 (fun t i j e=>by dsimp [b,z];rw [labelB i j e])
    (fun t i j=>cap t _ _ (ag i) (bg j) (ab i j)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun t=>Z t F) κ κ0 L κL xInf yInf zL zs (fun t i=>cap t _ _ (ag i) fg (Ne.symm (fa i)))
    ?_ D (le_of_lt Dp) (fun t i=>by rw [dot_comm];exact Db t i) pL yL ox fx
  · intro t i j
    rw [bn,bn]
    have X := gc t i j
    have T := mul_le_mul_of_nonneg_right HC (mul_nonneg (mul_nonneg (sq t) (n0 t (o i))) (n0 t (o j)))
    grind only
  · intro t i p j H
    have no : o i≠A j := by rw [labelB i p H];exact Ne.symm (ab j p)
    have X := xs t i _ (ag j) no
    rw [labelB i p H,dot_comm (Z t (B p)) (Z t (A j))] at X
    have T := mul_le_mul_of_nonneg_right SC (mul_nonneg (le_of_lt (sp t)) (gap t _ _ (ag j) (bg p) (ab j p)))
    grind only
  · intro t i j p q Lb _ La
    have ne : o i≠o j := by rw [labelB i p Lb,labelA j q La];exact Ne.symm (ab q p)
    have E := gs t i j ne
    rw [labelB i p Lb,labelA j q La,dot_comm] at E
    have X := mul_le_mul_of_nonneg_right GC (mul_nonneg (sq t) (gap t _ _ (ag q) (bg p) (ab q p)))
    grind only
  · intro t i j p _ La
    have ne : o i≠B j := by rw [labelA i p La];exact ab p j
    have X := xs t i _ (bg j) ne
    rw [labelA i p La] at X
    have T := mul_le_mul_of_nonneg_right SC (mul_nonneg (le_of_lt (sp t)) (gap t _ _ (ag p) (bg j) (ab p j)))
    grind only
  · intro t i j
    rw [bn,zn,dot_comm]
    have X := xc t _ (bg j) i
    have T := mul_le_mul_of_nonneg_right QC (mul_nonneg
      (mul_nonneg (le_of_lt (sp t)) (n0 t (o i))) (n0 t (B j)))
    grind only
  · intro t i I J
    rw [bn]
    exact le_trans (free t i I J) MC
  · intro t i j I J
    rw [site_abs_mul_nonnegative _ _ (le_of_lt (zp t j)),dot_comm]
    have H := mul_le_mul_of_nonneg_left (xc t _ (bg j) i) (le_of_lt (zp t j))
    have E : z t j*N t (B j)=1 := compact_weight_profile_mass _ _
    have rBound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (large t) Q0) (n0 t (o i))
    have R' := mul_le_mul_of_nonneg_left (free t i I J) (mul_nonneg Q0 (le_of_lt Sp))
    calc
      _ ≤ z t j*((Q*s t)*N t (B j)*N t (o i)) := H
      _ = (z t j*N t (B j))*(Q*s t*N t (o i)) := by grind only
      _ = Q*s t*N t (o i) := by rw [E,Lean.Grind.Semiring.one_mul]
      _ ≤ (Q*Smax)*N t (o i) := rBound
      _ ≤ Q*Smax*M := R'
      _ ≤ C := FC
  · intro t i j _ La
    have ne : o i≠F := by rw [labelA i j La];exact Ne.symm (fa j)
    have X := xs t i F fg ne
    rw [labelA i j La] at X
    have T := mul_le_mul_of_nonneg_right SC (mul_nonneg (le_of_lt (sp t)) (gap t _ _ (ag j) fg (Ne.symm (fa j))))
    grind only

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
