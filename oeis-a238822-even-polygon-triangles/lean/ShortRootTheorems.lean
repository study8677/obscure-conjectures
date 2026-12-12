import SelfRootTheorem
import QuadRelations

namespace A238822Even.FiniteRelations

open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius SmallRootTable
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

def shortTable (d : Nat) : List Int := if d=1 then table6 else table30

theorem shortTable_eq {d j : Nat} (hd : d=1∨d=5) (hj : j<6*d) :
    lookup (shortTable d) j=packed d j := by
  rcases hd with rfl|rfl
  · exact table6_correct ⟨j,hj⟩
  · exact table30_correct ⟨j,hj⟩

theorem short_sum_packed (d : Nat) (hd : d=1∨d=5) (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ts : List Nat) (len : ts.length≤6) (bd : ∀ j∈ts, j<6*d) :
    sumR ts (fun j => x^j)=0 ↔ (ts.map (lookup (shortTable d))).sum=0 := by
  have e : ts.map (lookup (shortTable d))=ts.map (packed d) :=
    List.map_congr_left (fun j hj=>shortTable_eq hd (bd j hj))
  rw [e]
  exact (root_sum_iff_packed d hd x hx hInt dom ts len bd).symm

theorem two_roots (d a b : Nat) (hd : d=1∨d=5) (ha : a<6*d) (hb : b<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR [a,b] (fun j => x^j)=0 ↔ b=(a+(6*d)/2)%(6*d) := by
  have cert : pairCheck (shortTable d) (6*d) a b=true := by
    rcases hd with rfl|rfl
    · exact short6.1 ⟨a,ha⟩ ⟨b,hb⟩
    · exact short30_pair ⟨a,ha⟩ ⟨b,hb⟩
  have hh : ∀ j∈[a,b], j<6*d := by
    intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ha
    · exact hb
  rw [short_sum_packed d hd x hx hInt dom [a,b] (by simp) hh]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  exact decide_eq_decide.mp (beq_iff_eq.mp cert)

theorem three_roots (d a b c : Nat) (hd : d=1∨d=5) (ha : a<6*d) (hb : b<6*d) (hc : c<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR [a,b,c] (fun j => x^j)=0 ↔ cyclicThree (6*d) a b c=true := by
  have cert : tripleCheck (shortTable d) (6*d) a b c=true := by
    rcases hd with rfl|rfl
    · exact short6.2 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    · exact (rows30 ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩).2.2
  have hh : ∀ j∈[a,b,c], j<6*d := by
    intro j h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  rw [short_sum_packed d hd x hx hInt dom [a,b,c] (by simp) hh]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  rw [← Int.add_assoc]
  exact ⟨fun h => (beq_iff_eq.mp cert).symm.trans (decide_eq_true h),
    fun h => of_decide_eq_true ((beq_iff_eq.mp cert).trans h)⟩

theorem four_self_roots (d shift a b : Nat) (hd : d=1∨d=5) (hs : shift<2)
    (ha : a<6*d) (hb : b<6*d)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR (pairDouble (6*d) shift a b) (fun j => x^j)=0 ↔
      stepStable (6*d) ((6*d)/2) (pairDouble (6*d) shift a b)=true := by
  have cert : quadCheck (shortTable d) (6*d) shift a b=true := by
    rcases hd with rfl|rfl
    · exact quad6_class ⟨shift,hs⟩ ⟨a,ha⟩ ⟨b,hb⟩
    · exact quad30_class ⟨shift,hs⟩ ⟨a,ha⟩ ⟨b,hb⟩
  have hh : ∀ j∈pairDouble (6*d) shift a b, j<6*d := by
    intro j h
    simp only [pairDouble,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ha
    · exact Nat.mod_lt _ (by omega)
    · exact hb
    · exact Nat.mod_lt _ (by omega)
  rw [short_sum_packed d hd x hx hInt dom _ (by simp [pairDouble]) hh]
  exact ⟨fun h => (beq_iff_eq.mp cert).symm.trans (decide_eq_true h),
    fun h => of_decide_eq_true ((beq_iff_eq.mp cert).trans h)⟩

end A238822Even.FiniteRelations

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
