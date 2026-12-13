import AWGNDyadicExponentialDominance
import AWGNGeneralUpperCounting

namespace AwgnCompletion
open AwgnFieldProjection (dot finSum finSum_le finSum_add finSum_scale)
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
local notation "R" => RatCompletion

private theorem exp_at_most_one_add_double (u : R) (u0 : 0≤u) (u1 : u≤1/2) :
    realExp u≤1+2*u := by
  have H := real_exp_nonnegative_argument_geometric u u0
  have L := mul_nonneg u0 (show 0≤1-2*u by grind)
  by_cases E : realExp u≤1+2*u
  · exact E
  · have G := mul_pos (show 0<1-u by grind) (show 0<realExp u-(1+2*u) by grind)
    grind

theorem dyadic_upper_count_budget (k g m : Nat) (g1 : 1≤g) (m1 : 1≤m)
    (a s : R) (ha : 0<a) (hs : 0<s) (hsmall : a≤1/64)
    (hgsmall : (g:R)*a≤1/16) (hactive : (s*(4*(g:R)*a*a))≤1/2)
    (hinactive : 2*(m:R)≤s*a/2) :
    orderedTangentEnergy realExp s (squareFreeUpperCode k g a)≤
      (1+2*(s*(4*(g:R)*a*a)))*(4*((k:R)*(k:R)-(k:R)))+
      (((k+k)+g:Nat):R)*(((k+k)+g:Nat):R)*(1/((2^m:Nat):R)) := by
  let M := (k+k)+g
  let f : Fin M→Fin M→R := fun i j=>if upperLeadingFlag i j then 1 else 0
  let z := s*(4*(g:R)*a*a)
  let η : R := 1/((2^m:Nat):R)
  have pow : (1:R)≤((2^m:Nat):R) := nat_real_le (show 1≤2^m from Nat.pow_pos (by omega))
  have e0 : 0≤η := by
    have H := inverse_positive_of_positive ((2^m:Nat):R) (by grind)
    exact AwgnFieldToolkit.le_of_lt H
  have ppoint i j :
      (if i=j then 0 else realExp (s*dot (squareFreeUpperCode k g a i) (squareFreeUpperCode k g a j)))≤
        (1+2*z)*f i j+η := by
    by_cases eq : i=j
    · subst j
      by_cases E : upperLeadingFlag i i=true
      · exact False.elim (leading_implies_distinct _ _ E rfl)
      · simp only [E,ite_true,f,Bool.false_eq_true,ite_false,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
        exact e0
    · have H := upper_pair_classification_general g1 a ha hsmall hgsmall i j eq
      let x := dot (squareFreeUpperCode k g a i) (squareFreeUpperCode k g a j)
      by_cases lead : upperLeadingFlag i j=true
      · have h := (show 0≤x ∧ x≤4*(g:R)*a*a by simpa only [lead,ite_true,x] using H)
        have h0 := mul_nonneg (AwgnFieldToolkit.le_of_lt hs) h.1
        have hL := mul_le_mul_of_nonneg_left h.2 (AwgnFieldToolkit.le_of_lt hs)
        have E := exp_at_most_one_add_double (s*x) h0 (by grind)
        simp only [eq,ite_false,f,lead,ite_true]
        change realExp (s*x)≤_
        grind
      · have h := (show x≤ -a/2 by simpa only [lead,Bool.false_eq_true,ite_false,x] using H)
        have hL := mul_le_mul_of_nonneg_left h (AwgnFieldToolkit.le_of_lt hs)
        have E := real_exp_dyadic_inactive_bound m m1 (s*x) (by grind)
        simp only [eq,ite_false,f,lead,Bool.false_eq_true,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
        exact E
  have G := finSum_le _ _ (fun i=>finSum_le _ _ (ppoint i))
  change orderedTangentEnergy realExp s (squareFreeUpperCode k g a)≤
    finSum (fun (i : Fin M)=>finSum (fun j=>(1+2*z)*f i j+η)) at G
  have Q : finSum (fun (i : Fin M)=>finSum (fun j=>(1+2*z)*f i j+η))=
      (1+2*z)*finSum (fun i=>finSum (f i))+(M:R)*(M:R)*η := by
    simp only [finSum_add,finSum_scale,finSum_const_real]
    grind
  rw [Q,leading_pair_count k g] at G
  exact G

theorem dyadic_explicit_upper (k g m : Nat) (k1 : 1≤k) (g1 : 1≤g) (m1 : 1≤m)
    (s : R) (sl : ((2^m:Nat):R)≤s) (su : s≤2*((2^m:Nat):R))
    (hsmall : 4*(m:R)/((2^m:Nat):R)≤1/64)
    (hgsmall : (g:R)*(4*(m:R)/((2^m:Nat):R))≤1/16)
    (hactive : s*(4*(g:R)*(4*(m:R)/((2^m:Nat):R))*(4*(m:R)/((2^m:Nat):R)))≤1/2) :
    ∃ X : Fin ((k+k)+g)→Fin (k+g)→R, (∀ i,dot (X i) (X i)=1) ∧
      orderedTangentEnergy realExp s X≤4*((k:R)*(k:R)-(k:R))+
       (512*(g:R)*(4*((k:R)*(k:R)-(k:R)))*(m:R)*(m:R)
        +2*(((k+k)+g:Nat):R)*(((k+k)+g:Nat):R))/s := by
  let P : R := ((2^m:Nat):R)
  let a : R := 4*(m:R)/P
  let T : R := 4*((k:R)*(k:R)-(k:R))
  let M : R := (((k+k)+g:Nat):R)
  let z := s*(4*(g:R)*a*a)
  have P1 : (1:R)≤P := nat_real_le (show 1≤2^m from Nat.pow_pos (by omega))
  have m1' : (1:R)≤(m:R) := nat_real_le m1
  have k1' : (1:R)≤(k:R) := nat_real_le k1
  have p0 : 0<P := by grind
  have s0 : 0<s := by grind
  have aP : a*P=4*(m:R) := AwgnFieldToolkit.div_mul_cancel (by grind)
  have a0 : 0<a := by
    by_cases E : 0<a
    · exact E
    · have H := mul_nonneg (show 0≤ -a by grind) (show 0≤P by grind)
      grind
  have T0 : 0≤T := by
    have K := mul_nonneg (show 0≤(k:R) by grind) (show 0≤(k:R)-1 by grind)
    dsimp [T]
    grind
  have aN := AwgnFieldToolkit.le_of_lt a0
  have lower := mul_le_mul_of_nonneg_right sl aN
  have upper := mul_le_mul_of_nonneg_right su aN
  have A : 0≤s*a := mul_nonneg (AwgnFieldToolkit.le_of_lt s0) aN
  have B : s*a≤8*(m:R) := by grind
  have b1 := mul_le_mul_of_nonneg_right B A
  have b2 := mul_le_mul_of_nonneg_left B (show 0≤8*(m:R) by grind)
  have b3 : (s*a)*(s*a)≤(8*(m:R))*(8*(m:R)) := by grind
  have c1 := mul_le_mul_of_nonneg_left b3 (show 0≤8*(g:R) from by
    have H := nat_real_nonnegative g
    grind)
  have CZ : s*(2*z)≤512*(g:R)*(m:R)*(m:R) := by dsimp [z]; grind
  have CW := mul_le_mul_of_nonneg_right CZ T0
  have invP := inverse_positive_of_positive P p0
  have up := mul_le_mul_of_nonneg_right su (AwgnFieldToolkit.le_of_lt invP)
  have Pdiv : (1/P)*P=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have div : s*(1/P)≤2 := by grind
  have M0 : 0≤M := nat_real_nonnegative _
  have MM := mul_nonneg M0 M0
  have V := mul_le_mul_of_nonneg_left div MM
  have E := dyadic_upper_count_budget k g m g1 m1 a s a0 s0 hsmall hgsmall hactive (by grind)
  change orderedTangentEnergy realExp s (squareFreeUpperCode k g a)≤(1+2*z)*T+M*M*(1/P) at E
  refine ⟨squareFreeUpperCode k g a,square_free_upper_code_unit k g a,?_⟩
  have K := mul_le_mul_of_nonneg_left E (AwgnFieldToolkit.le_of_lt s0)
  have O : orderedTangentEnergy realExp s (squareFreeUpperCode k g a)-T≤
      (512*(g:R)*T*(m:R)*(m:R)+2*M*M)/s := by
    apply le_div_of_mul_le _ _ _ s0
    grind only
  dsimp [T,M] at O
  grind only

end AwgnCompletion
