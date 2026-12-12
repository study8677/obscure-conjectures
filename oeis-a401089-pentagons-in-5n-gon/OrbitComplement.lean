import OddCount
import EvenExceptionalCompleteness

namespace A401089.OrbitComplement
open Lean.Grind ComplexPair SupportGeometry SupportFourier UnlabelledChords RationalCauchy

theorem half_by_involution {B : Type} (xs : List B) (f : B → B) (p : B → Bool)
    (hn : xs.Nodup) (hF : ∀ x∈xs, f x∈xs ∧ f (f x)=x)
    (hP : ∀ x∈xs,p (f x)= !(p x)) :
    2*(xs.filter p).length=xs.length := by
  let yes := xs.filter p
  let no := xs.filter (fun x => !(p x))
  have inj (a b : B) (ha : a∈xs) (hb : b∈xs) (h : f a=f b) : a=b := by
    have h1 := congrArg f h
    rw [(hF a ha).2,(hF b hb).2] at h1
    exact h1
  have nd (g : B→Bool) : ((xs.filter g).map f).Nodup := by
    change List.Pairwise (fun a b => a≠b) ((xs.filter g).map f)
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (hn.filter g)
    intro a b ha hb hne h
    exact hne (inj a b (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 h)
  have hYes : yes.map f ⊆ no := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_filter.mp hv
    have hN := hP v h.1
    rw [h.2] at hN
    exact List.mem_filter.mpr ⟨(hF v h.1).1,by rw [hN]; rfl⟩
  have hNo : no.map f ⊆ yes := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have h := List.mem_filter.mp hv
    exact List.mem_filter.mpr ⟨(hF v h.1).1,(hP v h.1).trans h.2⟩
  have h1 := (nd p).length_le_of_subset hYes
  have h2 := (nd (fun x => !(p x))).length_le_of_subset hNo
  rw [List.length_map] at h1 h2
  have h3 : (xs.filter p).length+(xs.filter (fun x => !(p x))).length=xs.length := by
    clear h1 h2 hYes hNo nd inj yes no hF hP hn
    induction xs with
    | nil => rfl
    | cons k ks ih => cases h : p k <;> simp [h] <;> omega
  change yes.length+no.length=xs.length at h3
  change yes.length≤no.length at h1
  change no.length≤yes.length at h2
  change 2*yes.length=xs.length
  omega

theorem complement_circle_offset (P : Int→Completion×Completion) (n : Int)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (e : Int) :
    circleZ P (5*n-e)= -conj (circleZ P e) := by
  have hM : P (5*n+5*n)=(-1,0) := by rwa [show 5*n+5*n=10*n by omega]
  rw [show 5*n-e= -e+5*n by omega,half_turn_circleZ P (5*n) (-e) hM ha,
    ← circleZ_conj P h0 ha hu]

theorem complement_geom_mean (P : Int→Completion×Completion) (n : Int)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (e : Int→Int) :
    sum5 (fun j => (circleZ P (5*n-e j)).re) =
      -sum5 (fun j => (circleZ P (e j)).re) := by
  have hh (i : Int) : (circleZ P (5*n-e i)).re= -(circleZ P (e i)).re := by
    rw [complement_circle_offset P n h0 hN ha hu (e i)]; rfl
  simp only [sum5,hh]
  grind


open PentagonEvenOrbit

def parityList (p : Nat) : List (List Nat) :=
  (expected 3).filter (fun t => t.all (fun e => e%2==p))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptional_complement_checks :
    (expected 3).all (fun t => complement 3 (complement 3 t)==t)=true ∧
      (parityList 0).length=40 ∧ (parityList 1).length=10 ∧
      (parityList 0).all (fun t => (parityList 0).contains (complement 3 t))=true ∧
      (parityList 1).all (fun t => (parityList 1).contains (complement 3 t))=true := by decide +kernel

theorem exceptional_half_counts (p : List Nat → Bool)
    (h : ∀ t∈expected 3,p (complement 3 t)= !(p t)) :
    ((parityList 0).filter p).length=20 ∧ ((parityList 1).filter p).length=5 ∧
      ((expected 3).filter p).length=45 := by
  have hn : (expected 3).Nodup := parity_and_uniqueness.2.2.2
  have invol (t : List Nat) (ht : t∈expected 3) : complement 3 (complement 3 t)=t :=
    beq_iff_eq.mp (List.all_eq_true.mp exceptional_complement_checks.1 _ ht)
  have h0 : (parityList 0).length=40 := exceptional_complement_checks.2.1
  have h1 : (parityList 1).length=10 := exceptional_complement_checks.2.2.1
  have h90 : (expected 3).length=90 := parity_and_uniqueness.1
  have hp0 := half_by_involution (parityList 0) (complement 3) p (hn.filter _)
    (fun t ht => ⟨List.contains_iff_mem.mp (List.all_eq_true.mp
      exceptional_complement_checks.2.2.2.1 _ ht),invol t (List.mem_filter.mp ht).1⟩)
    (fun t ht => h t (List.mem_filter.mp ht).1)
  have hp1 := half_by_involution (parityList 1) (complement 3) p (hn.filter _)
    (fun t ht => ⟨List.contains_iff_mem.mp (List.all_eq_true.mp
      exceptional_complement_checks.2.2.2.2 _ ht),invol t (List.mem_filter.mp ht).1⟩)
    (fun t ht => h t (List.mem_filter.mp ht).1)
  have hpA := half_by_involution (expected 3) (complement 3) p hn
    (fun t ht => ⟨List.contains_iff_mem.mp (List.all_eq_true.mp
      EvenExceptionalCompleteness.all_expected_checks.2.2.1 _ ht),invol t ht⟩) h
  omega

end A401089.OrbitComplement
