import AWGNPhysicalVirtualOwnerProjection
import AWGNScaledRowRelativeScoreTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

def maskOwnerSource {a d : Nat} (live : Fin a→Bool) (Z : Fin a→Fin d→R) (i : Fin a) : Fin d→R :=
  if live i then Z i else fun _=>0

set_option maxHeartbeats 1900000 in
theorem masked_virtual_owner_row_load {n a d : Nat}
    (W : Fin n→Fin d→R) (Z : Fin a→Fin d→R) (F : Fin d→R) (o : Fin n→Option (Fin a))
    (live : Fin a→Bool) (θ : Fin a→R) (s K C B : R)
    (sp : 0<s) (tp : ∀ i,0<θ i) (K0 : 0≤K) (C0 : 0≤C) (B0 : 0≤B)
    (mass : finSum (fun i=>if live i then θ i else 0)=1)
    (cap : ∀ i,live i=true→dot (Z i) F≤K)
    (external : ∀ i j,o i=some j→live j=true→realAbs (dot (W i) F)≤C*s*(K-dot (Z j) F))
    (inactive : ∀ i j,o i=some j→live j=false→dot (W i) F=0)
    (free : ∀ i,o i=none→realAbs (dot (W i) F)≤B) :
    let ρ := fun i=>match o i with | some j=>θ j/s | none=>1
    let U := coordinates (maskOwnerSource live Z) θ
    (∀ i,0<ρ i) ∧ dot U F≤K ∧
      finSum (fun i=>ρ i*realAbs (dot (W i) F))≤((n:R)*C)*(K-dot U F)+(n:R)*B := by
  intro ρ U
  let w := fun i=>if live i then θ i else (0:R)
  have eq : U=coordinates (maskOwnerSource live Z) w := by
    funext j
    unfold U coordinates
    congr 1
    funext i
    cases E:live i
    · simp only [maskOwnerSource,w,E,Bool.false_eq_true,ite_false,AwgnFieldToolkit.mul_zero]
    · simp only [maskOwnerSource,w,E,ite_true]
  rw [eq]
  let V := coordinates (maskOwnerSource live Z) w
  have w0 i : 0≤w i := by
    cases E:live i
    · simpa only [w,E,Bool.false_eq_true,ite_false] using (AwgnFieldToolkit.le_refl : (0:R)≤0)
    · simpa only [w,E,ite_true] using le_of_lt (tp i)
  have cap' i : dot (maskOwnerSource live Z i) F≤K := by
    cases E:live i
    · simp only [maskOwnerSource,E,Bool.false_eq_true,ite_false,AwgnFieldProjection.dot_comm,
        AwgnFieldProjection.dot_zero_right]
      exact K0
    · simpa only [maskOwnerSource,E,ite_true] using cap i E
  have overall : dot V F≤K := centroid_dot_cap _ w F K mass w0 cap'
  have gap : K-dot V F=finSum (fun j=>w j*(K-dot (maskOwnerSource live Z j) F)) := by
    rw [AwgnFieldProjection.dot_comm V F]
    unfold V
    rw [AwgnFieldProjection.dot_coordinates]
    have E : (fun j=>w j*(K-dot (maskOwnerSource live Z j) F))=
        (fun j=>K*w j-w j*dot F (maskOwnerSource live Z j)) := by
      funext j;rw [AwgnFieldProjection.dot_comm];grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,mass]
    grind only
  have entry j : w j*(K-dot (maskOwnerSource live Z j) F)≤K-dot V F := by
    rw [gap]
    exact nonnegative_finSum_term_le (fun j=>w j*(K-dot (maskOwnerSource live Z j) F))
      (fun i=>mul_nonneg (w0 i) (by have H:=cap' i;grind only)) j
  have pos i : 0<ρ i := by
    cases H:o i with
    | none => simp only [ρ,H];grind only
    | some j => simpa only [ρ,H] using (dual_positive_quantities_nonzero _ _ (tp j) sp).2.2.2
  refine ⟨pos,overall,?_⟩
  have c0 := mul_nonneg C0 (show 0≤K-dot V F by grind only)
  have per i : ρ i*realAbs (dot (W i) F)≤C*(K-dot V F)+B := by
    cases H:o i with
    | none =>
      have J := free i H
      simp only [ρ,H,Lean.Grind.Semiring.one_mul]
      grind only
    | some j =>
      cases J:live j
      · rw [inactive i j H J,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,
          AwgnFieldToolkit.mul_zero]
        grind only
      · have P := mul_le_mul_of_nonneg_left (external i j H J) (le_of_lt (pos i))
        have Q := mul_le_mul_of_nonneg_left (entry j) C0
        have A := AwgnFieldToolkit.div_mul_cancel (a:=θ j) (show s≠0 by grind only)
        simp only [ρ,H] at P ⊢
        simp only [w,maskOwnerSource,J,ite_true] at Q
        calc
          _ ≤ (θ j/s)*(C*s*(K-dot (Z j) F)) := P
          _ = C*(θ j*(K-dot (Z j) F)) := by grind only
          _ ≤ C*(K-dot V F) := Q
          _ ≤ _ := by grind only
  have L := AwgnFieldProjection.finSum_le _ _ per
  rw [finSum_const_real] at L
  exact le_trans L (by grind only)

set_option maxHeartbeats 2300000 in
theorem physical_masked_virtual_owner_receiver {n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (o : Fin n→Option (Fin a)) (g : Fin a→Fin b) (live : Fin a→Bool) (s : Nat→R)
    (α θ N : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (S : VirtualOwnerScaleFamily g s α θ N w lam L P D)
    (Nw : Nat→Fin n→R) (H Q G M K C B : R)
    (H0 : 0≤H) (Q0 : 0≤Q) (G0 : 0≤G) (M0 : 0≤M) (K0 : 0≤K) (C0 : 0≤C) (B0 : 0≤B)
    (Nw0 : ∀ t i,0≤Nw t i)
    (owned : ∀ t i j,o i=some j→Nw t i=N t j)
    (free : ∀ t i,o i=none→Nw t i≤M)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤H*(s t*s t)*Nw t i*Nw t j)
    (sharp : ∀ t i j u v,o i=some u→o j=some v→g u≠g v→
      realAbs (axisDefect (W t) i j)*(α t u*α t v)≤G*(s t*s t)*D t (g u) (g v))
    (force : ∀ t i j,realAbs (dot (W t j) (Z t i))≤Q*s t*Nw t j*N t i)
    (forceSharp : ∀ t i j u,o j=some u→g u≠g i→
      realAbs (dot (W t j) (Z t i))*(α t u*α t i)≤C*s t*D t (g u) (g i))
    (mass : ∀ t,finSum (fun i=>if live i then θ t i else 0)=1)
    (cap : ∀ t i,live i=true→dot (Z t i) (F t)≤K)
    (external : ∀ t i j,o i=some j→live j=true→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (inactive : ∀ t i j,o i=some j→live j=false→dot (W t i) (F t)=0)
    (bd : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤B) :
    let U := fun t=>coordinates (maskOwnerSource live (Z t)) (θ t)
    ∃ J : Nat,RelativeScoreTail (fun t=>dot (U (t+J)) (F (t+J)))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hw (t+J)) (U (t+J)))
        (orthogonalResidual (W (t+J)) (hw (t+J)) (F (t+J)))) K := by
  intro U
  let ρ := fun t i=>match o i with | some j=>θ t j/s t | none=>1
  let Z' := fun t=>maskOwnerSource live (Z t)
  have Z0 (x : Fin d→R) : realAbs (dot x (fun _=>0))=0 := by
    rw [AwgnFieldProjection.dot_zero_right]
    unfold realAbs;split <;> grind only
  have f0 t i j : realAbs (dot (W t j) (Z' t i))≤Q*s t*Nw t j*N t i := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0]
      exact mul_nonneg (mul_nonneg (mul_nonneg Q0 (le_of_lt (S.sp t))) (Nw0 t j)) (S.n0 t i)
    · simpa only [Z',maskOwnerSource,E,ite_true] using force t i j
  have fs t i j u (hj : o j=some u) (ne : g u≠g i) :
      realAbs (dot (W t j) (Z' t i))*(α t u*α t i)≤C*s t*D t (g u) (g i) := by
    cases E:live i
    · rw [show Z' t i=(fun _=>0) by simp only [Z',maskOwnerSource,E,Bool.false_eq_true,ite_false],Z0,
        AwgnFieldToolkit.zero_mul]
      exact mul_nonneg (mul_nonneg C0 (le_of_lt (S.sp t))) (S.g0 t u i ne)
    · simpa only [Z',maskOwnerSource,E,ite_true] using forceSharp t i j u hj ne
  have load t := masked_virtual_owner_row_load (W t) (Z t) (F t) o live (θ t) (s t) K C B
    (S.sp t) (S.tp t) K0 C0 B0 (mass t) (cap t) (external t) (inactive t) (bd t)
  have N0 := nat_real_nonnegative n
  exact scaled_row_relative_score_tail W hw U F ρ K ((n:R)*C) ((n:R)*B)
    (fun t=>(load t).1) (mul_nonneg N0 C0) (mul_nonneg N0 B0)
    (physical_virtual_owner_gram_vanish W o g s α θ N w lam L P D S Nw H G M H0 G0 M0 Nw0 owned free coarse sharp)
    (weighted_raw_forcing_from_entry_limits W Z' θ ρ (fun t i=>le_of_lt (S.tp t i)) (fun t=>(load t).1)
      (physical_virtual_owner_forcing_vanish W Z' o g s α θ N w lam L P D S Nw Q C M Q0 C0 Nw0 owned free f0 fs))
    (fun t=>(load t).2.1) (fun t=>(load t).2.2)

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
