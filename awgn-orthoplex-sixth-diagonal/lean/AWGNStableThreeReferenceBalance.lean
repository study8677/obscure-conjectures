import AWGNMovingSpan
import AWGNSecondDifferenceNormalizer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent finSum)
open AwgnFieldToolkit (mul_pos le_of_lt)

theorem vanishing_times_eventually_bounded_nonnegative
    (x g : Nat→R) (L : R) (Lp : 0<L)
    (xl : RealConverges x 0) (en : ∃ N,∀ t,N≤t→0≤g t ∧ g t≤L) :
    RealConverges (fun t=>x t*g t) 0 := by
  obtain ⟨N,H⟩ := en
  let q := fun t=>if N≤t then g t/L else 0
  have mul t (nt : N≤t) : q t*L=g t := by
    unfold q
    rw [ite_eq_left nt]
    exact AwgnFieldToolkit.div_mul_cancel (by grind only)
  have q0 t : 0≤q t := by
    by_cases nt : N≤t
    · have A := (H t nt).1
      have M := mul t nt
      by_cases X : 0≤q t
      · exact X
      · have K := mul_pos (show 0< -(q t) by grind only) Lp
        grind only
    · simp only [q,ite_eq_right nt]
      exact AwgnFieldToolkit.le_refl
  have q1 t : q t≤1 := by
    by_cases nt : N≤t
    · have A := (H t nt).2
      have M := mul t nt
      by_cases X : q t≤1
      · exact X
      · have K := mul_pos (show 0<q t-1 by grind only) Lp
        grind only
    · simp only [q,ite_eq_right nt]
      grind only
  have P := limit_mul _ _ _ _ (bounded_weight_times_vanishing q x q0 q1 xl) (limit_const L)
  rw [AwgnFieldToolkit.zero_mul] at P
  apply limit_congr_eventually_equal _ _ _ P
  refine ⟨N,fun t nt=>?_⟩
  have M := mul t nt
  grind only

theorem positive_buffer_bounds_normalizer_ratio (d w h α : Nat→R)
    (dp : ∀ t,0<d t) (wp : ∀ t,0<w t) (ap : ∀ t,0<α t)
    (dL : RealConverges (fun t=>d t*h t) 1)
    (buf : ∃ N,∀ t,N≤t→1≤w t*h t*α t) :
    ∃ N,∀ t,N≤t→0≤d t/(w t*α t) ∧ d t/(w t*α t)≤2 := by
  obtain ⟨N,H⟩ := buf
  obtain ⟨J,JH⟩ := dL 1 (by grind only)
  refine ⟨N+J,fun t ht=>?_⟩
  have H := H t (by omega)
  have X := (JH t (by omega)).1
  have P := mul_pos (wp t) (ap t)
  have E : (d t/(w t*α t))*(w t*α t)=d t := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have B := mul_pos (dp t) (inverse_positive_of_positive _ P)
  have d0 : 0≤d t/(w t*α t) := AwgnFieldToolkit.le_of_lt (show 0<d t/(w t*α t) by grind only)
  have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H d0
  have Eq : (d t/(w t*α t))*(w t*h t*α t)=d t*h t := by
    calc
      _=((d t/(w t*α t))*(w t*α t))*h t := by grind only
      _=_ := by rw [E]
  rw [Lean.Grind.Semiring.mul_one,Eq] at T
  exact ⟨d0,by grind only⟩

/-- Repair a first pair balance against three moving linear tests.
The two new exterior mixture rates can be arbitrarily far apart.
One normalized difference column drives the small first-pair correction. -/
theorem stable_three_reference_balance
    (A B : Nat→Fin 2→Fin 3→R) (α u : Nat→Fin 2→R) (w d : Nat→R)
    (q : Fin 3→R) (y : Fin 2→Fin 3→R) (m : Fin 3→R) (β : Fin 2→R)
    (α0 : ∀ t i,0<α t i) (u0 : ∀ t i,0<u t i) (w0 : ∀ t,0<w t) (_d0 : ∀ t,0<d t)
    (dL : ∀ j,RealConverges (fun t=>d t*(A t 0 j-A t 1 j)) (q j))
    (BL : ∀ i j,RealConverges (fun t=>u t i*B t i j) (y i j))
    (mL : ∀ j,RealConverges (fun t=>w t*(α t 0*A t 0 j+α t 1*A t 1 j)) (m j))
    (small : ∀ i,∃ N,∀ t,N≤t→0≤d t/(w t*α t i) ∧ d t/(w t*α t i)≤2)
    (hi : CoordinateIndependent (Fin.cases q y))
    (bp : ∀ i,0<β i) (E : ∀ j,β 0*y 0 j+β 1*y 1 j= -(m j)) :
    ∃ J : Nat,∃ δ : Nat→R,∃ b : Nat→Fin 2→R,
      RealConverges δ 0 ∧
      (∀ i,RealConverges (fun t=>b t i) (β i)) ∧
      (∀ t i,0<b t i) ∧
      let e := fun t=>δ t*d (t+J)/w (t+J)
      let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (t+J) 0+e t) (fun _=>α (t+J) 1-e t)
      let r := fun t i=>b t i*u (t+J) i/w (t+J)
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t i,0<θ t i ∧ 0<r t i) ∧
      (∀ t j,θ t 0*A (t+J) 0 j+θ t 1*A (t+J) 1 j+
        r t 0*B (t+J) 0 j+r t 1*B (t+J) 1 j=0) := by
  let N : Nat→Fin 3→Fin 3→R := fun t=>Fin.cases
    (fun j=>d t*(A t 0 j-A t 1 j)) (fun i j=>u t i*B t i j)
  let V : Fin 3→Fin 3→R := Fin.cases q y
  let target := fun t j=> -(w t*(α t 0*A t 0 j+α t 1*A t 1 j))
  let targetL := fun j=> -(m j)
  let cL : Fin 3→R := Fin.cases 0 β
  have NV i j : RealConverges (fun t=>N t i j) (V i j) :=
    Fin.cases (dL j) (fun i=>BL i j) i
  have TL j : RealConverges (fun t=>target t j) (targetL j) := limit_neg _ _ (mL j)
  have sol : coordinates V cL=targetL := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size]
    change (0:R)*q j+(β 0*y 0 j+(β 1*y 1 j+0))=-(m j)
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero]
    exact E j
  have nz i : cL i=projectionCoefficients V hi targetL i := (congrFun (coefficients_eq_of_representation V hi targetL cL sol) i).symm
  let c := movingCoefficients N target
  have CL i : RealConverges (fun t=>c t i) (cL i) := by
    rw [nz]
    exact moving_coefficients_limit N V target targetL hi NV TL i
  obtain ⟨J,HJ⟩ := eventual_representation_of_moving_span N V hi NV
  have G i j : RealConverges (fun t=>AwgnFieldProjection.codeGram (N t) i j)
      (AwgnFieldProjection.codeGram V i j) := limit_dot _ _ _ _ (NV i) (NV j)
  have g0 := independent_gram_trivial V hi
  obtain ⟨T,HT⟩ := limit_invertibility_stable (fun t=>AwgnFieldProjection.codeGram (N t))
    (AwgnFieldProjection.codeGram V) (matrixInverse (AwgnFieldProjection.codeGram V) g0) G (matrix_inverse_left _ g0)
  have rows t (ht : T≤t) : CoordinateIndependent (N t) := by
    intro x h i
    exact HT t ht x ((AwgnFieldProjection.codeGram_kernel_iff (N t) x).mpr h) i
  have exactC t (jt : J≤t) (tt : T≤t) : coordinates (N t) (c t)=target t :=
    HJ t jt _ (AwgnFieldProjection.basis_spans (N t) (rows t tt) _)
  have extPos (i : Fin 2) : ∃ J,∀ t,J≤t→0<c t i.succ := limit_strict_positive_eventually (CL i.succ) (bp i)
  obtain ⟨P,HP⟩ := general_finite_common_tail (fun t (i : Fin 2)=>0<c t i.succ) extPos
  have close (i : Fin 2) : ∃ J,∀ t,J≤t→
      -(1/2:R)≤c t 0*(d t/(w t*α t i)) ∧ c t 0*(d t/(w t*α t i))≤1/2 := by
    have F := vanishing_times_eventually_bounded_nonnegative (fun t=>c t 0) _ 2
      (by grind only) (CL 0) (small i)
    obtain ⟨Q,hQ⟩ := F (1/2) (by grind only)
    refine ⟨Q,fun t ht=>?_⟩
    have H := hQ t ht
    grind only
  obtain ⟨Q,HQ⟩ := general_finite_common_tail _ close
  let K := J+T+P+Q
  let sg := fun t=>t+K
  let δ := fun t=>c (sg t) 0
  let b := fun t (i : Fin 2)=>c (sg t) i.succ
  refine ⟨K,δ,b,convergence_after_common_tail _ _ (CL 0) K,
    fun i=>convergence_after_common_tail _ _ (CL i.succ) K,fun t i=>HP _ (by dsimp [sg,K];omega) i,?_⟩
  intro e θ r
  have bpos t i : 0<b t i := HP _ (by dsimp [sg,K];omega) i
  have ew t : e t*w (sg t)=δ t*d (sg t) :=
    AwgnFieldToolkit.div_mul_cancel (by have J:=w0 (sg t);grind only)
  have rw t i : r t i*w (sg t)=b t i*u (sg t) i :=
    AwgnFieldToolkit.div_mul_cancel (by have J:=w0 (sg t);grind only)
  have limE t i : -(α (sg t) i/2)≤e t ∧ e t≤α (sg t) i/2 := by
    have H := HQ (sg t) (by dsimp [sg,K];omega) i
    let c := δ t*(d (sg t)/(w (sg t)*α (sg t) i))
    have M : c*(w (sg t)*α (sg t) i)=δ t*d (sg t) := by
      have J : (d (sg t)/(w (sg t)*α (sg t) i))*(w (sg t)*α (sg t) i)=d (sg t) :=
        AwgnFieldToolkit.div_mul_cancel (by have J:=mul_pos (w0 (sg t)) (α0 (sg t) i);grind only)
      dsimp [c];grind only
    have CE : c*α (sg t) i=e t := by
      have eq : (c*α (sg t) i-e t)*w (sg t)=0 := by have J:=ew t;grind only
      by_cases H : c*α (sg t) i=e t
      · exact H
      · by_cases D : 0<c*α (sg t) i-e t
        · have Z := mul_pos D (w0 (sg t));grind only
        · have Z := mul_pos (show 0< -(c*α (sg t) i-e t) by grind only) (w0 (sg t));grind only
    change -(1/2:R)≤c ∧ c≤1/2 at H
    have H0 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H.1 (le_of_lt (α0 (sg t) i))
    have H1 := AwgnFieldToolkit.mul_le_mul_of_nonneg_right H.2 (le_of_lt (α0 (sg t) i))
    rw [CE] at H0 H1
    grind only
  have θB t i : α (sg t) i/2≤θ t i ∧ θ t i≤2*α (sg t) i := by
    refine Fin.cases ?_ (fun i=>?_) i
    · change α (sg t) 0/2≤α (sg t) 0+e t ∧ α (sg t) 0+e t≤2*α (sg t) 0
      have H:=limE t 0; have J:=α0 (sg t) 0;grind only
    · have I : i.succ=(1:Fin 2) := Fin.ext (by change i.val+1=1;have h:=i.isLt;omega)
      rw [I]
      change α (sg t) 1/2≤α (sg t) 1-e t ∧ α (sg t) 1-e t≤2*α (sg t) 1
      have H:=limE t 1; have J:=α0 (sg t) 1;grind only
  refine ⟨θB,?_,?_⟩
  · intro t i
    have H := (θB t i).1
    have J := α0 (sg t) i
    have P := mul_pos (bpos t i) (u0 (sg t) i)
    have W := inverse_positive_of_positive _ (w0 (sg t))
    have Z := mul_pos P W
    exact ⟨by grind only,by dsimp [r];grind only⟩
  · intro t j
    have eq := congrFun (exactC (sg t) (by dsimp [sg,K];omega) (by dsimp [sg,K];omega)) j
    unfold coordinates at eq
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at eq
    change δ t*(d (sg t)*(A (sg t) 0 j-A (sg t) 1 j))+
      (b t 0*(u (sg t) 0*B (sg t) 0 j)+b t 1*(u (sg t) 1*B (sg t) 1 j))=
      -(w (sg t)*(α (sg t) 0*A (sg t) 0 j+α (sg t) 1*A (sg t) 1 j)) at eq
    let v := θ t 0*A (sg t) 0 j+θ t 1*A (sg t) 1 j+r t 0*B (sg t) 0 j+r t 1*B (sg t) 1 j
    have ve : v*w (sg t)=0 := by
      have E := ew t
      have R0 := rw t 0
      have R1 := rw t 1
      unfold v
      change ((α (sg t) 0+e t)*A (sg t) 0 j+(α (sg t) 1-e t)*A (sg t) 1 j+
        r t 0*B (sg t) 0 j+r t 1*B (sg t) 1 j)*w (sg t)=0
      grind only
    change v=0
    by_cases H : v=0
    · exact H
    · by_cases V : 0<v
      · have Z := mul_pos V (w0 (sg t));grind only
      · have Z := mul_pos (show 0< -v by grind only) (w0 (sg t));grind only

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
