import AWGNMovingFullNormalSolve
import AWGNNestedPairSingletonPositiveWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel)

set_option maxHeartbeats 6800000 in
theorem physical_pair_regular_full_support_exact_balance {n m : Nat}
    (W : Nat→Fin n→Fin (n+(m+1))→R) (W0 : Fin n→Fin (n+(m+1))→R)
    (E0 : Fin (n+(m+1))→R) (E : Fin m→Fin (n+(m+1))→R)
    (WI : CoordinateIndependent W0) (EI : CoordinateIndependent (Fin.cases E0 E))
    (cross : ∀ i j,dot (W0 i) (Fin.cases E0 E j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (A : Nat→Fin 2→Fin (n+(m+1))→R) (B : Nat→Fin m→Fin (n+(m+1))→R)
    (α : Nat→Fin 2→R) (δ w : Nat→R) (z : Nat→Fin m→R)
    (ap : ∀ t i,0<α t i) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (aN : ∀ t i j,dot (W t i) (A t j)=0) (bN : ∀ t i j,dot (W t i) (B t j)=0)
    (aL : ∀ j,RealConverges (fun t=>δ t*(A t 0 j-A t 1 j)) (E0 j))
    (bL : ∀ i j,RealConverges (fun t=>z t i*B t i j) (E i j))
    (x : Fin (n+(m+1))→R) (c : Fin m→R) (cp : ∀ i,0<c i)
    (anti : x=(fun j=> -(coordinates E c j)))
    (xL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (x j))
    (room : ∀ i,∃ N,∀ t,N≤t→0≤δ t/(w t*α t i) ∧ δ t/(w t*α t i)≤2) :
    ∃ J : Nat,∃ α' : Nat→Fin 2→R,∃ β : Nat→Fin m→R,
      (∀ t i,0<α' t i ∧ α (t+J) i≤2*α' t i ∧ α' t i≤2*α (t+J) i) ∧
      (∀ t i,0<β t i) ∧ (∀ i,RealConverges (fun t=>w (t+J)*β t i/z (t+J) i) (c i)) ∧
      ∀ t j,coordinates (A (t+J)) (α' t) j+coordinates (B (t+J)) (β t) j=0 := by
  let C : Nat→Fin (m+1)→Fin (n+(m+1))→R := fun t=>Fin.cases
    (fun j=>δ t*(A t 0 j-A t 1 j)) (fun i j=>z t i*B t i j)
  let P := fun t j=>w t*coordinates (A t) (α t) j
  have CL i j : RealConverges (fun t=>C t i j) (Fin.cases E0 E i j) :=
    Fin.cases (aL j) (fun i=>bL i j) i
  have CN t i j : dot (W t i) (C t j)=0 := by
    refine Fin.cases ?_ (fun j=>?_) j
    · change dot (W t i) (fun j=>δ t*(A t 0 j-A t 1 j))=0
      rw [dot_scale_right_real,AwgnFieldProjection.dot_sub,aN,aN];grind only
    · change dot (W t i) (fun l=>z t j*B t j l)=0
      rw [dot_scale_right_real,bN,AwgnFieldToolkit.mul_zero]
  have PN t i : dot (W t i) (P t)=0 := by
    dsimp [P]
    rw [dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
    have eq : (fun j=>α t j*dot (W t i) (A t j))=(fun _=>0) := by funext j;rw [aN,AwgnFieldToolkit.mul_zero]
    rw [eq,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero]
  have rep : coordinates (Fin.cases E0 E) (Fin.cases 0 c)=(fun j=> -(x j)) := by
    funext j
    rw [coordinates,AwgnFieldProjection.finSum_succ]
    change 0*E0 j+coordinates E c j=_
    have Z := congrFun anti j
    grind only
  obtain ⟨J,b,bL',eq⟩ := moving_full_normal_exact_cancel W W0 (Fin.cases E0 E) C P x
    (Fin.cases 0 c) WI EI cross WL CL xL CN PN rep
  have b0L : RealConverges (fun t=>b t 0) 0 := bL' 0
  have bl i : RealConverges (fun t=>b t i.succ) (c i) := bL' i.succ
  obtain ⟨N,HN⟩ := general_finite_common_tail (fun t i=>0<b t i.succ)
    (fun i=>limit_strict_positive_eventually (bl i) (cp i))
  let d := fun t=>b t 0*δ (t+J)/w (t+J)
  let e : Nat→Fin 2→R := fun t=>Fin.cases (d t) (fun _ : Fin 1=> -(d t))
  have rs i : RealConverges (fun t=>d t/α (t+J) i) 0 :=
    nested_signed_correction_ratio (fun t=>b t 0) (fun t=>w (t+J)) (fun t=>δ (t+J))
      (fun t=>α (t+J)) (fun t=>ap _) (fun t=>wp _) b0L (fun i=>by
        obtain ⟨N,H⟩ := room i
        exact ⟨N,fun t ht=>H _ (by omega)⟩) i
  have eL i : RealConverges (fun t=>e t i/α (t+J) i) 0 := by
    refine Fin.cases (rs 0) (fun i=>?_) i
    have P := limit_neg _ _ (rs i.succ)
    have E (t : Nat) : e t i.succ/α (t+J) i.succ= -(d t/α (t+J) i.succ) := by dsimp [e];grind only
    simpa only [E,show -(0:R)=0 by grind only] using P
  obtain ⟨M,HM⟩ := nested_signed_weights_of_small_relative (fun t=>α (t+J)) e (fun t=>ap _) eL
  let T := N+M
  let α' := fun t i=>α ((t+T)+J) i+e (t+T) i
  let β := fun t i=>b (t+T) i.succ*z ((t+T)+J) i/w ((t+T)+J)
  have shift t : t+(T+J)=(t+T)+J := by omega
  have there (t : Nat) (i : Fin m) : 0<b (t+T) i.succ := HN _ (by dsimp [T];omega) i
  refine ⟨T+J,α',β,?_,?_,?_,?_⟩
  · intro t i
    rw [shift]
    have Eq : t+T=t+N+M := by dsimp [T];omega
    simpa only [Eq,α'] using HM (t+N) i
  · exact fun t i=>(dual_positive_quantities_nonzero _ _ (mul_pos (there t i) (zp _ _)) (wp _)).2.2.2
  · intro i
    have P := convergence_after_common_tail _ _ (bl i) T
    have E t : w (t+(T+J))*β t i/z (t+(T+J)) i=b (t+T) i.succ := by
      rw [shift]
      have B := div_mul_cancel (a:=b (t+T) i.succ*z ((t+T)+J) i)
        (show w ((t+T)+J)≠0 by have H:=wp ((t+T)+J);grind only)
      have zN : z ((t+T)+J) i≠0 := by have P:=zp ((t+T)+J) i;grind only
      have Q := div_mul_cancel (a:=1) zN
      dsimp [β]
      grind only
    simpa only [E] using P
  · intro t j
    rw [shift]
    let l := t+T
    have wn : w (l+J)≠0 := by have P:=wp (l+J);grind only
    have dn := div_mul_cancel (a:=b l 0*δ (l+J)) wn
    have E := eq l j
    rw [coordinates,AwgnFieldProjection.finSum_succ] at E
    change w (l+J)*coordinates (A (l+J)) (α (l+J)) j+
      (b l 0*(δ (l+J)*(A (l+J) 0 j-A (l+J) 1 j))+
        finSum (fun i=>b l i.succ*(z (l+J) i*B (l+J) i j)))=0 at E
    have unfoldA : w (l+J)*coordinates (A (l+J)) (α' t) j=
        w (l+J)*coordinates (A (l+J)) (α (l+J)) j+
          b l 0*(δ (l+J)*(A (l+J) 0 j-A (l+J) 1 j)) := by
      unfold coordinates
      simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      change w (l+J)*((α (l+J) 0+d l)*A (l+J) 0 j+(α (l+J) 1- d l)*A (l+J) 1 j)=_
      dsimp only [d]
      grind only
    have unfoldB : w (l+J)*coordinates (B (l+J)) (β t) j=
        finSum (fun i=>b l i.succ*(z (l+J) i*B (l+J) i j)) := by
      rw [coordinates,←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      have K := div_mul_cancel (a:=b l i.succ*z (l+J) i) wn
      dsimp only [β]
      grind only
    have H := congrArg (fun x:R=>(1/w (l+J))*x) (show
      w (l+J)*(coordinates (A (l+J)) (α' t) j+coordinates (B (l+J)) (β t) j)=0 from by
      rw [show ∀ a b c:R,a*(b+c)=a*b+a*c by intros;grind only,unfoldA,unfoldB]
      grind only)
    have I := div_mul_cancel (a:=1) wn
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
