import PolynomialRootBound
import RadixBridge

namespace A401089.MonicRemainder
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum PolynomialRootBound
attribute [local instance] Ring.intCast Semiring.natCast

variable {A : Type} [CommRing A]

def evalInt (x : A) (l : List Int) : A := evaluate x (l.map (fun c : Int => (c:A)))

theorem evalInt_cons (x : A) (a : Int) (as : List Int) :
    evalInt x (a::as)=(a:A)+x*evalInt x as := rfl

theorem evalInt_zeros (x : A) (n : Nat) : evalInt x (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,evalInt_cons,ih,Ring.intCast_zero,Semiring.mul_zero]
    grind

theorem evalInt_append (x : A) (a b : List Int) :
    evalInt x (a++b)=evalInt x a+x^a.length*evalInt x b := by
  induction a with
  | nil =>
    change evalInt x b=0+x^0*evalInt x b
    rw [Semiring.pow_zero,Semiring.one_mul]
    grind
  | cons h t ih =>
    simp only [List.cons_append,evalInt_cons,List.length_cons,ih,Semiring.pow_succ]
    grind

theorem evalInt_zipSub (x : A) (a b : List Int) (d : Int) (hL : a.length=b.length) :
    evalInt x (a.zipWith (fun c e => c-d*e) b)=evalInt x a-(d:A)*evalInt x b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [List.length_cons] at hL
    change (0:A)=0-(d:A)*0
    grind
  | cons c as ih =>
    cases b with
    | nil => simp at hL
    | cons e bs =>
      have h := Nat.succ.inj hL
      simp only [List.zipWith_cons_cons,evalInt_cons,ih _ h,Ring.intCast_sub,Ring.intCast_mul]
      grind

theorem evalInt_zipAdd (x : A) (a b : List Int) (hL : a.length=b.length) :
    evalInt x (a.zipWith (·+·) b)=evalInt x a+evalInt x b := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [List.length_cons] at hL
    change (0:A)=0+0
    grind
  | cons c as ih =>
    cases b with
    | nil => simp at hL
    | cons e bs =>
      have h := Nat.succ.inj hL
      simp only [List.zipWith_cons_cons,evalInt_cons,ih _ h,Ring.intCast_add]
      grind

def step (phi r : List Int) : List Int :=
  (0 :: r.take (phi.length-1)).zipWith (fun a b => a-r.getLast!*b) phi

def powers (phi : List Int) (j : Nat) : List Int :=
  Nat.rec (1 :: List.replicate (phi.length-1) 0) (fun _ r => step phi r) j

theorem step_length (phi r : List Int) (hPhi : 0<phi.length) (hL : r.length=phi.length) :
    (step phi r).length=phi.length := by
  rw [step,List.length_zipWith,List.length_cons,List.length_take,hL]
  omega

theorem evalInt_step (x : A) (phi r : List Int) (hPhi : 0<phi.length)
    (hL : r.length=phi.length) (hZ : evalInt x phi+x^phi.length=0) :
    evalInt x (step phi r)=x*evalInt x r := by
  have hr : r≠[] := by intro h; simp [h] at hL; omega
  have hx (a : Int) : evalInt x [a]=(a:A) := by
    rw [evalInt_cons]; change (a:A)+x*0=(a:A); grind
  have hR : evalInt x (r.take (phi.length-1))+x^(phi.length-1)*(r.getLast!:A)=evalInt x r := by
    have hh := List.dropLast_concat_getLast hr
    have hf := congrArg (evalInt x) hh
    rw [evalInt_append,hx,List.length_dropLast,hL,List.dropLast_eq_take,hL] at hf
    rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast hr)]; exact hf
  have ht : (0 :: r.take (phi.length-1)).length=phi.length := by
    rw [List.length_cons,List.length_take,hL]
    omega
  rw [step,evalInt_zipSub x _ _ _ ht,evalInt_cons,Ring.intCast_zero]
  have hh := congrArg (x*·) hR
  have hP : x*x^(phi.length-1)=x^phi.length := by
    rw [CommSemiring.mul_comm,← Semiring.pow_succ,show phi.length-1+1=phi.length by omega]
  have hFull : x*(evalInt x (List.take (phi.length-1) r))+
        (r.getLast!:A)*x^phi.length=x*evalInt x r := by
    calc
      _ = x*(evalInt x (List.take (phi.length-1) r))+
        (r.getLast!:A)*(x*x^(phi.length-1)) := by rw [hP]
      _ = x*(evalInt x (List.take (phi.length-1) r)+x^(phi.length-1)*(r.getLast!:A)) := by grind
      _ = _ := hh
  grind

theorem powers_length (phi : List Int) (hPhi : 0<phi.length) (j : Nat) :
    (powers phi j).length=phi.length := by
  induction j with
  | zero => change (List.replicate (phi.length-1) (0:Int)).length+1=phi.length; rw [List.length_replicate]; omega
  | succ j ih => exact step_length phi _ hPhi ih

theorem evalInt_powers (x : A) (phi : List Int) (hPhi : 0<phi.length)
    (hZ : evalInt x phi+x^phi.length=0) (j : Nat) :
    evalInt x (powers phi j)=x^j := by
  induction j with
  | zero =>
    change evalInt x (1 :: List.replicate (phi.length-1) 0)=x^0
    rw [evalInt_cons,evalInt_zeros,Ring.intCast_one,Semiring.pow_zero]
    grind
  | succ j ih =>
    change evalInt x (step phi (powers phi j))=x^(j+1)
    rw [evalInt_step x phi _ hPhi (powers_length phi hPhi j) hZ,ih,Semiring.pow_succ,
      CommSemiring.mul_comm]

theorem evalInt_vectorSum (x : A) (n : Nat) (rows : List (List Int))
    (hL : ∀ r∈rows, r.length=n) :
    evalInt x (PentagonRadix.vectorSum n rows) = (rows.map (evalInt x)).foldr (·+·) 0 := by
  induction rows with
  | nil => exact evalInt_zeros x n
  | cons r rs ih =>
    have hR := hL r List.mem_cons_self
    have hS (s : List Int) (hs : s∈rs) : s.length=n := hL s (List.mem_cons_of_mem _ hs)
    change evalInt x (r.zipWith (·+·) (PentagonRadix.vectorSum n rs))=
      evalInt x r+(rs.map (evalInt x)).foldr (·+·) 0
    rw [evalInt_zipAdd x _ _ (hR.trans (PentagonRadix.vectorSum_length n hS).symm),ih hS]


def coeffList (cs : List Int) (i : Nat) : Int := cs[i]?.getD 0

theorem coeffList_upper (cs : List Int) : Upper (coeffList cs) cs.length := by
  intro i hi
  simp [coeffList,List.getElem?_eq_none hi]

theorem evalInt_horner (x : A) (cs : List Int) :
    evalInt x cs=horner x (coeffList cs) cs.length := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    change (a:A)+x*evalInt x as=(a:A)+x*horner x (tail (coeffList (a::as))) as.length
    have e : tail (coeffList (a::as))=coeffList as := by
      funext j
      rfl
    rw [e,ih]

theorem evalInt_zero_iff_coeffs (x : A) (N : Nat) (hn : 1<N) (hx : IsExactRoot x N)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (row : List Int) (hL : row.length≤(unitIndices N).length) :
    evalInt x row=0 ↔ row=List.replicate row.length 0 := by
  constructor
  · intro h
    rw [evalInt_horner] at h
    have hz := lower_degree_independent x N row.length hn hx hL hInt dom _ (coeffList_upper row)
      ⟨row.length,coeffList_upper row,h⟩
    have hall (a : Int) (ha : a∈row) : a=0 := by
      obtain ⟨i,hi,hG⟩ := List.mem_iff_getElem.mp ha
      have he := hz i
      rw [coeffList,List.getElem?_eq_getElem hi,hG] at he
      exact he
    have hRepl (l : List Int) (h : ∀ a∈l, a=0) : l=List.replicate l.length 0 := by
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.length_cons,List.replicate_succ,h a List.mem_cons_self,
          ← ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    exact hRepl row hall
  · intro h
    calc
      evalInt x row=evalInt x (List.replicate row.length 0) := congrArg _ h
      _=0 := evalInt_zeros _ _

theorem sum_powers_eq_eval (x : A) (phi : List Int) (hPhi : 0<phi.length)
    (hZ : evalInt x phi+x^phi.length=0) (terms : List Nat) :
    sumR terms (fun k => x^k) =
      evalInt x (PentagonRadix.vectorSum phi.length (terms.map (powers phi))) := by
  rw [evalInt_vectorSum _ _ _ (by
    intro row hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact powers_length phi hPhi j)]
  simp only [List.map_map,Function.comp_def,evalInt_powers x phi hPhi hZ]
  induction terms with
  | nil => rfl
  | cons k ks ih =>
    change x^k+sumR ks (fun k => x^k)=x^k+((ks.map (fun j => x^j)).foldr (·+·) 0)
    rw [ih]

theorem sum_powers_zero_iff_vector (x : A) (N : Nat) (hN : 1<N) (hx : IsExactRoot x N)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (phi : List Int) (hPhi : 0<phi.length) (hLen : phi.length≤(unitIndices N).length)
    (hZ : evalInt x phi+x^phi.length=0) (terms : List Nat) :
    sumR terms (fun k => x^k)=0 ↔ PentagonRadix.vectorSum phi.length (terms.map (powers phi)) =
      List.replicate phi.length 0 := by
  have hh : (PentagonRadix.vectorSum phi.length (terms.map (powers phi))).length=phi.length := by
    apply PentagonRadix.vectorSum_length
    intro row hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact powers_length phi hPhi j
  rw [sum_powers_eq_eval x phi hPhi hZ,evalInt_zero_iff_coeffs x N hN hx hInt dom _ (hh.symm ▸ hLen),hh]

end A401089.MonicRemainder
