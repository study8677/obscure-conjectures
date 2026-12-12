import EvenSemanticLink

namespace A401089.EvenExceptionalCompleteness
open Lean.Grind RootCharacterSum EvenSemanticLink PentagonEvenOrbit
attribute [local instance] Ring.intCast Semiring.natCast

def expectedGood (D : Nat) (t : List Nat) : Bool :=
  t.all (domain D).contains && actualZero (vals D) t && isExtra D (vals D) t

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_expected_checks :
    (expected 1).all (expectedGood 1)=true ∧ (expected 3).all (expectedGood 3)=true ∧
      (expected 3).all (fun t => (expected 3).contains (complement 3 t))=true ∧
      (expected 3).all (fun t => t != complement 3 t)=true := by decide +kernel

theorem expected_checked (D : Nat) (hD : D=1 ∨ D=3) (t : List Nat) (ht : t∈expected D) :
    expectedGood D t=true := by
  rcases hD with rfl | rfl
  · exact List.all_eq_true.mp all_expected_checks.1 t ht
  · exact List.all_eq_true.mp all_expected_checks.2.1 t ht

theorem expected_decode (D a b c d e : Nat) (hD : D=1 ∨ D=3)
    (ht : [a,b,c,d,e]∈expected D) :
    (∀ u∈[a,b,c,d,e],u∈domain D) ∧ four (vals D) a b c d e=0 ∧
    contained D a b c d e=true ∧ mean (vals D) a b c d e≠0 ∧
    ¬(a=b ∧ a=c ∧ a=d ∧ a=e) ∧ [a,b,c,d,e]∉generic D := by
  have h := expected_checked D hD [a,b,c,d,e] ht
  simp only [expectedGood,Bool.and_eq_true] at h
  have hDoms (u : Nat) (hu : u∈[a,b,c,d,e]) : u∈domain D :=
    List.contains_iff_mem.mp (List.all_eq_true.mp h.1.1 _ hu)
  have hF : four (vals D) a b c d e=0 := beq_iff_eq.mp h.1.2
  have hExtra := h.2
  simp [isExtra,Bool.and_eq_true] at hExtra
  obtain ⟨⟨⟨hG,hC⟩,hM⟩,hNg⟩ := hExtra
  exact ⟨hDoms,hF,hG,hM,(by omega),hNg⟩

theorem expected_semantic {A : Type} [CommRing A] (D a b c d e : Nat) (hD : D=1 ∨ D=3)
    (x : A) (hx : IsExactRoot x (20*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ht : [a,b,c,d,e]∈expected D) :
    evenSum D x [(0,a),(1,b),(2,c),(3,d),(4,e)]=0 ∧
      evenSum D x [(0,a),(0,b),(0,c),(0,d),(0,e)]≠0 ∧
      contained D a b c d e=true := by
  obtain ⟨hDom,hF,hG,hM,_,_⟩ := expected_decode D a b c d e hD ht
  have hA : a<10*D := (domain_bounds (hDom a (by simp))).2
  have hB : b<10*D := (domain_bounds (hDom b (by simp))).2
  have hC : c<10*D := (domain_bounds (hDom c (by simp))).2
  have hD' : d<10*D := (domain_bounds (hDom d (by simp))).2
  have hE : e<10*D := (domain_bounds (hDom e (by simp))).2
  have h1 (t : Nat×Nat) (ht : t∈([(0,a),(1,b),(2,c),(3,d),(4,e)] : List (Nat×Nat))) :
      t.1<5 ∧ t.2<10*D := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [hA,hB,hC,hD',hE]
  have h2 (t : Nat×Nat) (ht : t∈([(0,a),(0,b),(0,c),(0,d),(0,e)] : List (Nat×Nat))) :
      t.1<5 ∧ t.2<10*D := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [hA,hB,hC,hD',hE]
  refine ⟨?_,?_,hG⟩
  · apply (evenSum_packed D hD x hx hInt dom _ (by simp) h1).mp
    simpa [four,Int.add_assoc] using hF
  · intro h
    apply hM
    have H := (evenSum_packed D hD x hx hInt dom _ (by simp) h2).mpr h
    simpa [mean,Int.add_assoc] using H

end A401089.EvenExceptionalCompleteness
