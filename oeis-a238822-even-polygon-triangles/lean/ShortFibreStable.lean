import ResidueLift
import ShortRootTheorems

namespace A238822Even.ResidueLift
open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius FiniteRelations
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

theorem stable_of_check {m s : Nat} {xs : List Nat} (h : stepStable m s xs=true) :
    Stable m s xs := by
  intro j jB
  exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr jB))

theorem stable_pair_from_table (d a b : Nat) (hd : d=1∨d=5) (ha : a<6*d) (hb : b<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : sumR [a,b] (fun j => x^j)=0) :
    Stable (6*d) ((6*d)/2) [a,b] := by
  have e := (two_roots d a b hd ha hb x hx hInt dom).mp hz
  apply stable_of_check
  subst b
  rcases hd with rfl|rfl
  · exact (by decide +kernel : ∀ a : Fin 6,
      stepStable 6 3 [a.val,(a.val+3)%6]=true) ⟨a,ha⟩
  · exact (by decide +kernel : ∀ a : Fin 30,
      stepStable 30 15 [a.val,(a.val+15)%30]=true) ⟨a,ha⟩

theorem stable_triple_from_table (d a b c : Nat) (hd : d=1∨d=5)
    (ha : a<6*d) (hb : b<6*d) (hc : c<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : sumR [a,b,c] (fun j => x^j)=0) :
    Stable (6*d) ((6*d)/3) [a,b,c] := by
  have cert := (three_roots d a b c hd ha hb hc x hx hInt dom).mp hz
  simp only [cyclicThree,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at cert
  apply stable_of_check
  rcases cert with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases hd with rfl|rfl
    · exact (by decide +kernel : ∀ a : Fin 6,
        stepStable 6 2 [a.val,(a.val+2)%6,(a.val+4)%6]=true) ⟨a,ha⟩
    · exact (by decide +kernel : ∀ a : Fin 30,
        stepStable 30 10 [a.val,(a.val+10)%30,(a.val+20)%30]=true) ⟨a,ha⟩
  · rcases hd with rfl|rfl
    · exact (by decide +kernel : ∀ a : Fin 6,
        stepStable 6 2 [a.val,(a.val+4)%6,(a.val+2)%6]=true) ⟨a,ha⟩
    · exact (by decide +kernel : ∀ a : Fin 30,
        stepStable 30 10 [a.val,(a.val+20)%30,(a.val+10)%30]=true) ⟨a,ha⟩

theorem stable_quad_from_table (d shift a b : Nat) (hd : d=1∨d=5) (hs : shift<2)
    (ha : a<6*d) (hb : b<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : sumR (pairDouble (6*d) shift a b) (fun j => x^j)=0) :
    Stable (6*d) ((6*d)/2) (pairDouble (6*d) shift a b) :=
  stable_of_check ((four_self_roots d shift a b hd hs ha hb x hx hInt dom).mp hz)

theorem no_single_root (x : A) {m j : Nat} (hx : x^m=1) (h1 : (1:A)≠0)
    (hj : j<m) : sumR [j] (fun k => x^k)≠0 := by
  intro h
  change x^j+0=0 at h
  rw [Semiring.add_zero] at h
  apply h1
  rw [← hx,← Nat.add_sub_of_le (Nat.le_of_lt hj),Semiring.pow_add,h,Semiring.zero_mul]

theorem empty_stable (m s : Nat) : Stable m s [] := by
  intro j _
  rfl

end A238822Even.ResidueLift

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
