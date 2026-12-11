import AWGNPairSingletonRayCoordinates
import AWGNConvexOppositePairRetune

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (div_mul_cancel le_of_lt mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 2200000 in
/-- Use the harmonic difference instead of an individual ray. The
pair correction keeps its exact total mass even if the two inverse
source scales are not comparable. -/
theorem harmonic_pair_singleton_moving_ray
    (A : Nat→Fin 2→Fin 3→R) (B E : Nat→Fin 3→R)
    (α : Nat→Fin 2→R) (u w z : Nat→R)
    (a b e m : Fin 3→R) (c : R)
    (wp : ∀ t,0<w t) (zp : ∀ t,0<z t) (up : ∀ t,0<u t)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (room : ∀ i,∃ N,∀ t,N≤t→0≤u t/(w t*α t i) ∧ u t/(w t*α t i)≤2)
    (aL : ∀ j,RealConverges (fun t=>u t*(A t 0 j-A t 1 j)) (a j))
    (bL : ∀ j,RealConverges (fun t=>z t*B t j) (b j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (mL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (m j))
    (ind : CoordinateIndependent (Fin.cases b (Fin.cases a (fun _ : Fin 1=>e))))
    (cp : 0<c) (opp : ∀ j,m j= -(c*b j)) :
    ∃ J : Nat,∃ θ : Nat→Fin 2→R,∃ r η : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/z (t+J)) c ∧
      (∀ t,finSum (θ t)=1) ∧
      (∀ t i,3*α (t+J) i/4≤θ t i ∧ θ t i≤5*α (t+J) i/4) ∧
      ∀ t j,coordinates (A (t+J)) (θ t) j+r t*B (t+J) j=η t*E (t+J) j := by
  let D := fun t j=>A t 0 j-A t 1 j
  let G : Nat→Fin 2→Fin 3→R := fun t=>Fin.cases (fun j=>coordinates (A t) (α t) j-D t j) (fun _ : Fin 1=>D t)
  have expand {d : Nat} (Z : Fin 2→Fin d→R) (c : Fin 2→R) (j : Fin d) :
      coordinates Z c j=c 0*Z 0 j+c 1*Z 1 j := by
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rfl
  have GE t j : coordinates (G t) (fun _=>1) j=coordinates (A t) (α t) j := by
    rw [expand]
    change 1*(coordinates (A t) (α t) j-D t j)+1*D t j=_
    grind only
  obtain ⟨J,r,δ,η,rp,rL,δL,_,fit⟩ := pair_singleton_moving_ray_coordinates
    G B E (fun _ _=>1) u w z a b e m c wp zp up aL bL eL (fun j=>by simpa only [GE] using mL j) ind cp opp
  obtain ⟨K,Kb⟩ := δL (1/16) (by grind only)
  obtain ⟨I,Ib⟩ := general_finite_common_tail (fun t i=>0≤u t/(w t*α t i) ∧ u t/(w t*α t i)≤2) room
  let T := (K+I)+J
  let s := fun t=>t+(K+I)
  have eq t : s t+J=t+T := by dsimp [s,T];omega
  let h := fun t=>δ (s t)*u (t+T)/w (t+T)
  let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (t+T) 0+h t) (fun _ : Fin 1=>α (t+T) 1-h t)
  refine ⟨T,θ,fun t=>r (s t),fun t=>η (s t)/w (t+T),fun t=>rp _,?_,fun t=>?_,fun t i=>?_,fun t j=>?_⟩
  · have L := convergence_after_common_tail _ _ rL (K+I)
    change RealConverges (fun t=>w (s t+J)*r (s t)/z (s t+J)) c at L
    simp only [eq] at L
    exact L
  · have Q := am (t+T)
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Q ⊢
    change (α (t+T) 0+h t)+(α (t+T) 1-h t)=1
    grind only
  · have hbox (i : Fin 2) : -(α (t+T) i/4)≤h t ∧ h t≤α (t+T) i/4 := by
      let x := α (t+T) i
      let q := u (t+T)/(w (t+T)*x)
      have xp : 0<x := ap _ _
      have W : 0<w (t+T) := wp _
      have D := Kb (s t) (by dsimp [s];omega)
      have Q := Ib (t+T) (by dsimp [T];omega) i
      change 0≤q ∧ q≤2 at Q
      have lo := mul_le_mul_of_nonneg_right (show -(1/16:R)≤δ (s t) by grind only) Q.1
      have hi := mul_le_mul_of_nonneg_right (show δ (s t)≤(1/16:R) by grind only) Q.1
      have qhi := AwgnFieldToolkit.mul_le_mul_of_nonneg_left Q.2 (show 0≤(1/16:R) by grind only)
      have lo' := mul_le_mul_of_nonneg_right (show -(1/4:R)≤δ (s t)*q by grind only) (le_of_lt xp)
      have hi' := mul_le_mul_of_nonneg_right (show δ (s t)*q≤(1/4:R) by grind only) (le_of_lt xp)
      have ueq := div_mul_cancel (a:=u (t+T)) (show w (t+T)*x≠0 from
        (dual_positive_quantities_nonzero _ _ W xp).2.2.1)
      have heq := div_mul_cancel (a:=δ (s t)*u (t+T)) (show w (t+T)≠0 by grind only)
      have weq := div_mul_cancel (a:=1) (show w (t+T)≠0 by grind only)
      have ee : δ (s t)*q*x=h t := by dsimp [q,h] at *;grind only
      rw [ee] at lo' hi'
      change -(x/4)≤h t ∧ h t≤x/4
      grind only
    refine Fin.cases ?_ (fun i=>?_) i
    · change 3*α (t+T) 0/4≤α (t+T) 0+h t ∧ α (t+T) 0+h t≤5*α (t+T) 0/4
      have H := hbox 0
      grind only
    · have i0 : i.succ=(1:Fin 2) := Fin.ext (by change i.val+1=1;have H:=i.isLt;omega)
      rw [i0]
      change 3*α (t+T) 1/4≤α (t+T) 1-h t ∧ α (t+T) 1-h t≤5*α (t+T) 1/4
      have H := hbox 1
      grind only
  · have F := fit (s t) j
    rw [eq,expand] at F
    change 1*(coordinates (A (t+T)) (α (t+T)) j-D (t+T) j)+
        (1+h t)*D (t+T) j+r (s t)*B (t+T) j=η (s t)/w (t+T)*E (t+T) j at F
    rw [expand] at F ⊢
    change (α (t+T) 0+h t)*A (t+T) 0 j+(α (t+T) 1-h t)*A (t+T) 1 j+
      r (s t)*B (t+T) j=η (s t)/w (t+T)*E (t+T) j
    dsimp only [D] at F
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
