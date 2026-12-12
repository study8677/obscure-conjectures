import TreeReduction

namespace A401089.PolynomialRootBound
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum TreeReduction
attribute [local instance] Ring.intCast Semiring.natCast

variable {A : Type} [CommRing A]

def evaluate (x : A) : List A → A
  | [] => 0
  | a::as => a+x*evaluate x as

/-- Synthetic division by X-y. The remainder is evaluate y cs. -/
def synthetic (y : A) : List A → List A
  | [] => []
  | [_] => []
  | _::b::bs => evaluate y (b::bs) :: synthetic y (b::bs)

theorem synthetic_length (y : A) (cs : List A) : (synthetic y cs).length=cs.length-1 := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    cases cs with
    | nil => rfl
    | cons b bs =>
      simp only [synthetic,List.length_cons,ih]
      omega

theorem evaluate_const_zero (x : A) (cs : List A) (h : ∀ a∈cs, a=0) :
    evaluate x cs=0 := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
    rw [evaluate,h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      Semiring.mul_zero]
    grind

theorem synthetic_identity (x y : A) (cs : List A) :
    evaluate x cs-evaluate y cs=(x-y)*evaluate x (synthetic y cs) := by
  induction cs with
  | nil => simp only [evaluate,synthetic]; grind
  | cons a cs ih =>
    cases cs with
    | nil => simp only [evaluate,synthetic]; grind
    | cons b bs =>
      change a+x*evaluate x (b::bs)-(a+y*evaluate y (b::bs))=
        (x-y)*(evaluate y (b::bs)+x*evaluate x (synthetic y (b::bs)))
      calc
        _ = (x-y)*evaluate y (b::bs)+x*(evaluate x (b::bs)-evaluate y (b::bs)) := by grind
        _ = _ := by rw [ih]; grind

theorem synthetic_all_zero (y : A) (cs : List A)
    (hv : evaluate y cs=0) (hS : ∀ a∈synthetic y cs, a=0) :
    ∀ a∈cs, a=0 := by
  induction cs with
  | nil => intro a ha; cases ha
  | cons a cs ih =>
    cases cs with
    | nil =>
      intro b hb
      rw [List.mem_singleton] at hb
      simp only [evaluate,Semiring.mul_zero,Semiring.add_zero] at hv
      exact hb.trans hv
    | cons b bs =>
      have h0 : evaluate y (b::bs)=0 := hS _ List.mem_cons_self
      have ht : ∀ a∈synthetic y (b::bs), a=0 := fun a ha => hS a (List.mem_cons_of_mem _ ha)
      have htail := ih h0 ht
      change a+y*evaluate y (b::bs)=0 at hv
      rw [h0,Semiring.mul_zero,Semiring.add_zero] at hv
      intro c hc
      rcases List.mem_cons.mp hc with e | h
      · exact e.trans hv
      · exact htail c h

theorem all_coefficients_zero (cs roots : List A) (hRoots : roots.Nodup)
    (hlen : cs.length≤roots.length)
    (hEval : ∀ x∈roots, evaluate x cs=0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    ∀ a∈cs, a=0 := by
  induction roots generalizing cs with
  | nil =>
    have hs : cs=[] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [hs]
  | cons r rs ih =>
    have hr := hEval r List.mem_cons_self
    apply synthetic_all_zero r cs hr
    have hh : (synthetic r cs).length≤rs.length := by
      rw [synthetic_length]
      simp only [List.length_cons] at hlen
      omega
    apply ih _ (List.nodup_cons.mp hRoots).2 hh
    intro s hs
    have hS := hEval s (List.mem_cons_of_mem _ hs)
    have he := synthetic_identity s r cs
    rw [hS,hr] at he
    have hProd : (s-r)*evaluate s (synthetic r cs)=0 := by grind
    apply (dom _ _ hProd).resolve_left
    intro h
    have hs' : s=r := by grind
    subst s
    exact (List.nodup_cons.mp hRoots).1 hs

theorem evaluate_map_range (x : A) (f : Coeff) (B : Nat) :
    evaluate x ((List.range B).map (fun i => (f i:A))) = horner x f B := by
  induction B generalizing f with
  | zero => rfl
  | succ B ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    change (f 0:A)+x*evaluate x ((List.range B).map (fun i => (tail f i:A)))=
      (f 0:A)+x*horner x (tail f) B
    rw [ih]

theorem lower_degree_independent (x : A) (N B : Nat) (hN : 1<N)
    (hx : IsExactRoot x N) (hB : B≤(unitIndices N).length)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f B) (hz : ZeroAt x f) :
    ∀ i, f i=0 := by
  let us := unitIndices N
  let rs := us.map (fun u => x^u)
  have hUs : us.Nodup := (List.nodup_range : (List.range N).Nodup).filter _
  have hMember (u : Nat) (hu : u∈us) : u<N ∧ Nat.Coprime u N := by
    have hh := List.mem_filter.mp hu
    exact ⟨List.mem_range.mp hh.1,of_decide_eq_true hh.2⟩
  have hRs : rs.Nodup := by
    change List.Pairwise (fun a b => a≠b) (us.map (fun u => x^u))
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hUs
    intro i j hi hj hne he
    exact hne (exact_root_power_injective x N i j (by omega) hx (hMember i hi).1 (hMember j hj).1 he)
  let cs := (List.range B).map (fun i => (f i:A))
  have hLen : cs.length≤rs.length := by simp [cs,rs,us,hB]
  have hEval (y : A) (hy : y∈rs) : evaluate y cs=0 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hU,hCop⟩ := hMember u hu
    have hp : 0<u := by
      by_cases h : u=0
      · subst u
        have h0 : Nat.gcd 0 N=1 := hCop
        simp at h0
        omega
      · omega
    rw [evaluate_map_range]
    exact zeroAt_bound (x^u) f B hF (coprime_root_transfer x N (by omega) hx.1 hInt dom u hp hCop f hz)
  have hc := all_coefficients_zero cs rs hRs hLen hEval dom
  intro i
  by_cases hi : i<B
  · exact Classical.byContradiction (fun h => hInt _ h
      (hc _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))
  · exact hF i (Nat.le_of_not_gt hi)

end A401089.PolynomialRootBound
