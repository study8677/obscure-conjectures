import AWGNNormalizedPhysicalPairPacket
import AWGNCanonicalOrthonormalAxes
import AWGNDualPairNormalGraphBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec coordinates finSum_partition CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel zero_mul add_zero)

theorem fixed_normal_tail_preserves_dot {n g : Nat}
    (W : Fin n→Fin (n+g)→R) (Rot : FixedOrthogonalMap (n+g))
    (rot : ∀ i,Rot.run (W i)=basisVec (Fin.castAdd g i))
    (p q : Fin (n+g)→R) (pn : ∀ i,dot (W i) p=0) :
    dot (normalTail (Rot.run p)) (normalTail (Rot.run q))=dot p q := by
  have h i : Rot.run p (Fin.castAdd g i)=0 := by
    have E := Rot.dot_preserve (W i) p
    rwa [rot,dot_comm (basisVec _),basis_dot,pn] at E
  have H := Rot.dot_preserve p q
  unfold dot at H
  rw [finSum_partition] at H
  simp only [h,zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add] at H
  exact H

theorem fixed_orthogonal_preserves_difference {n : Nat} (Rot : FixedOrthogonalMap n)
    (x y : Fin n→R) :
    Rot.run (fun j=>x j-y j)=(fun j=>Rot.run x j-Rot.run y j) := by
  have H := Rot.mix_preserve x y 1 (-1)
  have E (a b : Fin n→R) : vectorMix a b 1 (-1)=fun j=>a j-b j := by
    funext j
    unfold vectorMix
    grind only
  simpa only [E] using H

set_option maxHeartbeats 3600000 in
/-- Convert the two unrotated normalized physical packets into exact balanced
positive source weights. The equality is in the original physical coordinates. -/
theorem normalized_physical_pair_packets_exact_balance {n : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (hW : ∀ t,CoordinateIndependent (W t))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (A B : Nat→Fin 2→Fin (n+3)→R) (s : Nat→R) (α β : Nat→Fin 2→R)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (e f x : Fin (n+3)→R) (a b : R)
    (ep : 0<dot e e) (fp : 0<dot f f) (xp : 0<dot x x) (ab : a*b<0)
    (en : ∀ i,dot (W0 i) e=0) (fn : ∀ i,dot (W0 i) f=0) (xn : ∀ i,dot (W0 i) x=0)
    (ef : dot e f=0) (ex : dot e x=0) (fx : dot f x=0)
    (PA : normalizedPhysicalPairPacket W hW A s α w e (fun j=>a*x j))
    (PB : normalizedPhysicalPairPacket W hW B s β u f (fun j=>b*x j)) :
    ∃ J : Nat, ∃ θ γ : Nat→Fin 2→R, ∃ r : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/u (t+J)) (-(a/b)) ∧
      (∀ t,θ t 0+θ t 1=α (t+J) 0+α (t+J) 1) ∧
      (∀ t,γ t 0+γ t 1=r t*(β (t+J) 0+β (t+J) 1)) ∧
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t i,r t*β (t+J) i/2≤γ t i ∧ γ t i≤2*(r t*β (t+J) i)) ∧
      ∀ t j,θ t 0*orthogonalResidual (W (t+J)) (hW (t+J)) (A (t+J) 0) j+
        θ t 1*orthogonalResidual (W (t+J)) (hW (t+J)) (A (t+J) 1) j+
        γ t 0*orthogonalResidual (W (t+J)) (hW (t+J)) (B (t+J) 0) j+
        γ t 1*orthogonalResidual (W (t+J)) (hW (t+J)) (B (t+J) 1) j=0 := by
  obtain ⟨αp,aL,_,_,d,_,dL,dB⟩ := PA
  obtain ⟨βp,bL,_,_,g,_,gL,gB⟩ := PB
  obtain ⟨Rot,rot⟩ := orthonormal_axes_can_be_canonical W0 Wo Woo
  let V := fun t i=>Rot.run (W t i)
  let A0 := fun t i=>orthogonalResidual (W t) (hW t) (A t i)
  let B0 := fun t i=>orthogonalResidual (W t) (hW t) (B t i)
  let C := fun t i=>Rot.run (A0 t i)
  let D := fun t i=>Rot.run (B0 t i)
  let E := fun j=>e j/dot e e
  let F := fun j=>f j/dot f f
  let Y := fun j=>b*x j
  let T := fun j=>a*x j
  have VP i j : RealConverges (fun t=>V t i j) (basisVec (Fin.castAdd 3 i) j) := by
    rw [←rot i]
    exact Rot.preserves_limits _ _ (WL i) j
  obtain ⟨J,head⟩ := normal_head_eventually_trivial V VP
  have JL (k : Nat→R) (z : R) (L : RealConverges k z) := convergence_after_common_tail _ _ L J
  have cn t i k : dot (C t i) (V t k)=0 := by
    dsimp [C,V,A0]
    rw [Rot.dot_preserve,dot_comm]
    exact orthogonal_residual_spec _ _ _ _
  have dn t i k : dot (D t i) (V t k)=0 := by
    dsimp [D,V,B0]
    rw [Rot.dot_preserve,dot_comm]
    exact orthogonal_residual_spec _ _ _ _
  have δ (Z : Nat→Fin 2→Fin (n+3)→R) (k : Nat→R) (z : Fin (n+3)→R)
      (H : ∀ j,RealConverges (fun t=>k t*(Z t 0 j-Z t 1 j)) (z j)) j :
      RealConverges (fun t=>k t*(normalTail (Rot.run (Z t 0)) j-normalTail (Rot.run (Z t 1)) j))
        (normalTail (Rot.run z) j) := by
    have H := Rot.preserves_limits _ _ H (Fin.natAdd n j)
    simp only [fixed_orthogonal_map_scale,fixed_orthogonal_preserves_difference] at H
    exact H
  have μ (Z : Nat→Fin 2→Fin (n+3)→R) (η : Nat→Fin 2→R) (k : Nat→R) (z : Fin (n+3)→R)
      (H : ∀ j,RealConverges (fun t=>k t*coordinates (Z t) (η t) j) (z j)) j :
      RealConverges (fun t=>k t*(η t 0*normalTail (Rot.run (Z t 0)) j+η t 1*normalTail (Rot.run (Z t 1)) j))
        (normalTail (Rot.run z) j) := by
    have H := Rot.preserves_limits _ _ H (Fin.natAdd n j)
    have eq (t : Nat) : coordinates (Z t) (η t)=vectorMix (Z t 0) (Z t 1) (η t 0) (η t 1) := by
      funext l
      unfold coordinates vectorMix
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size]
      change η t 0 * Z t 0 l + (η t 1 * Z t 1 l + 0)=_
      grind only
    simp only [fixed_orthogonal_map_scale,eq,Rot.mix_preserve] at H
    exact H
  have Es : E=(fun j=>(1/dot e e)*e j) := by funext j;dsimp [E];grind only
  have Fs : F=(fun j=>(1/dot f f)*f j) := by funext j;dsimp [F];grind only
  have bne : b≠0 := by
    intro H
    rw [H,AwgnFieldToolkit.mul_zero] at ab
    grind only
  have cpos : 0< -(a/b) := by
    have H := AwgnFieldToolkit.mul_pos (show 0< -(a*b) by grind only)
      (inverse_positive_of_positive _ (show 0<b*b by
        by_cases P : 0<b
        · exact mul_pos P P
        · have H := mul_pos (show 0< -b by grind only) (show 0< -b by grind only)
          grind only))
    have J := div_mul_cancel (a:=1) bne
    grind only
  let e3 := normalTail (Rot.run E)
  let f3 := normalTail (Rot.run F)
  let y3 := normalTail (Rot.run Y)
  let x3 := normalTail (Rot.run T)
  have side : ∀ j,x3 j= -((-(a/b))*y3 j) := by
    intro j
    dsimp [x3,y3,T,Y]
    simp only [fixed_orthogonal_map_scale,normalTail]
    have E := div_mul_cancel (a:=a) bne
    grind only
  have EN i : dot (W0 i) E=0 := by rw [Es,dot_scale_right_real,en,AwgnFieldToolkit.mul_zero]
  have FN i : dot (W0 i) F=0 := by rw [Fs,dot_scale_right_real,fn,AwgnFieldToolkit.mul_zero]
  have YN i : dot (W0 i) Y=0 := by unfold Y;rw [dot_scale_right_real,xn,AwgnFieldToolkit.mul_zero]
  have gE : dot e3 e3≠0 := by
    dsimp [e3];rw [fixed_normal_tail_preserves_dot W0 Rot rot _ _ EN,Es,dot_scale_left_real,dot_scale_right_real]
    have H := mul_pos (inverse_positive_of_positive _ ep) (mul_pos (inverse_positive_of_positive _ ep) ep)
    grind only
  have gF : dot f3 f3≠0 := by
    dsimp [f3];rw [fixed_normal_tail_preserves_dot W0 Rot rot _ _ FN,Fs,dot_scale_left_real,dot_scale_right_real]
    have H := mul_pos (inverse_positive_of_positive _ fp) (mul_pos (inverse_positive_of_positive _ fp) fp)
    grind only
  have gY : dot y3 y3≠0 := by
    dsimp [y3];rw [fixed_normal_tail_preserves_dot W0 Rot rot _ _ YN]
    unfold Y
    rw [dot_scale_left_real,dot_scale_right_real]
    have H := div_mul_cancel (a:=1) bne
    intro N
    have J := congrArg (fun k:R=>(1/b)*(1/b)*k) N
    grind only
  have gEF : dot e3 f3=0 := by
    dsimp [e3,f3];rw [fixed_normal_tail_preserves_dot W0 Rot rot _ _ EN,Es,Fs,dot_scale_left_real,dot_scale_right_real,
      ef,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.mul_zero]
  have gEY : dot e3 y3=0 := by
    dsimp [e3,y3];rw [fixed_normal_tail_preserves_dot W0 Rot rot _ _ EN,Es]
    unfold Y
    rw [dot_scale_left_real,dot_scale_right_real,ex,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.mul_zero]
  have gFY : dot f3 y3=0 := by
    dsimp [f3,y3];rw [fixed_normal_tail_preserves_dot W0 Rot rot _ _ FN,Fs]
    unfold Y
    rw [dot_scale_left_real,dot_scale_right_real,fx,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.mul_zero]
  let H : Fin 3→Fin 3→R := Fin.cases e3 (Fin.cases f3 (fun _ : Fin 1=>y3))
  have ind : CoordinateIndependent H := by
    apply AwgnFieldProjection.orthogonal_independent
    · intro i
      refine Fin.cases gE (fun l=>Fin.cases gF (fun _=>gY) l) i
    · intro i j
      refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>?_) i) i
      · refine Fin.cases (fun N=>False.elim (N rfl)) (fun j=>Fin.cases (fun _=>gEF) (fun _ _=>gEY) j) j
      · refine Fin.cases (fun _=>(dot_comm _ _).trans gEF)
          (fun j=>Fin.cases (fun N=>False.elim (N rfl)) (fun _ _=>gFY) j) j
      · refine Fin.cases (fun _=>(dot_comm _ _).trans gEY)
          (fun j=>Fin.cases (fun _=>(dot_comm _ _).trans gFY) (fun j N=>False.elim (N (congrArg (fun k : Fin 1=>k.succ.succ) (Subsingleton.elim i j)))) j) j
  obtain ⟨K,da,db,r,_,_,rl,rp,ha,hb,zero⟩ := dual_pair_three_reference_normal_graph
    (fun t=>V (t+J)) (fun t=>head _ (Nat.le_add_left ..)) (fun t=>C (t+J)) (fun t=>D (t+J))
    (fun t i k=>cn _ i k) (fun t i k=>dn _ i k)
    (fun t=>α (t+J)) (fun t=>β (t+J)) (fun t=>w (t+J)) (fun t=>u (t+J))
    (fun t=>d (t+J)) (fun t=>g (t+J)) e3 f3 x3 y3 (-(a/b))
    (fun t=>αp _) (fun t=>βp _) (fun t=>wp _) (fun t=>up _)
    (fun j=>JL _ _ (δ A0 d E dL j)) (fun j=>JL _ _ (δ B0 g F gL j))
    (fun j=>JL _ _ (μ A0 α w T aL j)) (fun j=>JL _ _ (μ B0 β u Y bL j))
    (fun i=>by obtain ⟨N,L⟩:=dB i;exact ⟨N,fun t ht=>L _ (Nat.le_trans ht (Nat.le_add_right ..))⟩)
    (fun i=>by obtain ⟨N,L⟩:=gB i;exact ⟨N,fun t ht=>L _ (Nat.le_trans ht (Nat.le_add_right ..))⟩)
    ind cpos side
  let l := fun t=>t+(K+J)
  let h := fun t=>da t*d (l t)/w (l t)
  let k := fun t=>db t*g (l t)/w (l t)
  let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (l t) 0+h t) (fun _ : Fin 1=>α (l t) 1-h t)
  let γ : Nat→Fin 2→R := fun t=>Fin.cases (r t*β (l t) 0+k t) (fun _ : Fin 1=>r t*β (l t) 1-k t)
  have eq t : t+K+J=l t := Nat.add_assoc .. 
  simp only [eq] at rl ha hb zero
  refine ⟨K+J,θ,γ,r,rp,rl,?_,?_,ha,hb,?_⟩
  · intro t
    change (α (l t) 0+h t)+(α (l t) 1-h t)=_
    grind only
  · intro t
    change (r t*β (l t) 0+k t)+(r t*β (l t) 1-k t)=_
    grind only
  · intro t j
    let z := fun l=>θ t 0*A0 (t+(K+J)) 0 l+θ t 1*A0 (t+(K+J)) 1 l+
      γ t 0*B0 (t+(K+J)) 0 l+γ t 1*B0 (t+(K+J)) 1 l
    have E : Rot.run z=(fun _=>0) := by
      funext j
      have eq' : z=vectorMix (vectorMix (A0 (l t) 0) (A0 (l t) 1) (θ t 0) (θ t 1))
          (vectorMix (B0 (l t) 0) (B0 (l t) 1) (γ t 0) (γ t 1)) 1 1 := by
        funext j
        unfold z vectorMix l
        grind only
      rw [eq',Rot.mix_preserve,Rot.mix_preserve,Rot.mix_preserve]
      unfold vectorMix
      have Z := zero t j
      change θ t 0*C (l t) 0 j+θ t 1*C (l t) 1 j+γ t 0*D (l t) 0 j+γ t 1*D (l t) 1 j=0 at Z
      dsimp [C,D] at Z
      grind only
    have H := Rot.dot_preserve z z
    rw [E,AwgnFieldProjection.dot_zero_right] at H
    exact AwgnFieldProjection.dot_self_eq_zero _ H.symm j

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
