import HalfRadiusShape
import FoldRadii

namespace A238822Even.ResidueLift

def TriFold (n : Nat) (r : Triple) : Prop :=
  r.1≠n ∧ r.1≠2*n ∧
  ((r.2.1=foldLeft n r.1 ∧ r.2.2=foldRight n r.1) ∨
   (r.2.1=foldRight n r.1 ∧ r.2.2=foldLeft n r.1))

private theorem signed_no_real {M a b c : Nat}
    (a0 : 0<a) (aB : a<M) (b0 : 0<b) (bB : b<M) (c0 : 0<c) (cB : c<M) :
    0∉signed (2*M) a b c ∧ M∉signed (2*M) a b c := by
  constructor <;> intro h <;>
    simp only [signed,List.mem_cons,List.not_mem_nil,or_false] at h <;> omega

private theorem unsigned_of_signed {M a b c i : Nat} (aB : a<M) (bB : b<M) (cB : c<M)
    (mem : i∈signed (2*M) a b c) : min i (2*M-i) ∈ [a,b,c] := by
  simp only [signed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Nat.min_def] <;> split <;> omega

private theorem wraps_once {M x : Nat} (ha : M≤x) (hb : x<2*M) : x%M=x-M := by
  rw [Nat.mod_eq_sub_mod ha,Nat.mod_eq_of_lt (by omega)]

theorem third_turn_radius_shape {n a b c : Nat}
    (a0 : 0<a) (aB : a<3*n) (b0 : 0<b) (bB : b<3*n) (c0 : 0<c) (cB : c<3*n)
    (h : Stable (6*n) (2*n) (signed (6*n) a b c)) :
    TriFold n (a,b,c) := by
  let xs := signed (6*n) a b c
  have N0 : 0<6*n := by omega
  have ha : a∈xs := by simp [xs,signed]
  have t1 : a+2*n∈xs := by
    have e := h a (by omega)
    rw [Nat.mod_eq_of_lt (show a+2*n<6*n by omega)] at e
    exact List.count_pos_iff.mp (e ▸ List.count_pos_iff.mpr ha)
  have t2 : (a+4*n)%(6*n) ∈ xs := by
    have e := h (a+2*n) (by omega)
    rw [show a+2*n+2*n=a+4*n by omega] at e
    exact List.count_pos_iff.mp (e ▸ List.count_pos_iff.mpr t1)
  have nreal : 0∉xs ∧ 3*n∉xs := by
    have H := signed_no_real a0 aB b0 bB c0 cB
    rw [show 2*(3*n)=6*n by omega] at H
    exact H
  have na : a≠n := fun e=>nreal.2 (by simpa [e,show n+2*n=3*n by omega] using t1)
  have na2 : a≠2*n := by
    intro e
    have E : (a+4*n)%(6*n)=0 := by rw [e,show 2*n+4*n=6*n by omega,Nat.mod_self]
    exact nreal.1 (E ▸ t2)
  have Rmem : foldRight n a∈[a,b,c] := by
    have H : a+2*n∈signed (2*(3*n)) a b c := by
      rw [show 2*(3*n)=6*n by omega]
      exact t1
    have Hd := unsigned_of_signed aB bB cB H
    rwa [show 2*(3*n)-(a+2*n)=4*n-a by omega] at Hd
  have Lmem : foldLeft n a∈[a,b,c] := by
    have H : (a+4*n)%(6*n) ∈ signed (2*(3*n)) a b c := by
      rw [show 2*(3*n)=6*n by omega]
      exact t2
    have Hd := unsigned_of_signed aB bB cB H
    have E : min ((a+4*n)%(6*n)) (2*(3*n)-(a+4*n)%(6*n))=foldLeft n a := by
      by_cases e : a<2*n
      · rw [Nat.mod_eq_of_lt (show a+4*n<6*n by omega)]
        unfold foldLeft
        simp only [Nat.min_def]
        split <;> omega
      · rw [wraps_once (show 6*n≤a+4*n by omega) (show a+4*n<2*(6*n) by omega)]
        unfold foldLeft
        simp only [Nat.min_def]
        split <;> omega
    rwa [E] at Hd
  have Lneq : foldLeft n a≠a := by unfold foldLeft; omega
  have Rneq : foldRight n a≠a := by
    simp only [foldRight,Nat.min_def]
    split <;> omega
  have LR := (folded_count_conditions a0 aB na na2).2.2.2
  change a≠n ∧ a≠2*n ∧ ((b=foldLeft n a ∧ c=foldRight n a) ∨
    (b=foldRight n a ∧ c=foldLeft n a))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at Rmem Lmem
  exact ⟨na,na2,by omega⟩

def orbit3 (n a : Nat) : List Nat := [a,(a+2*n)%(6*n),(a+4*n)%(6*n)]

private theorem orbit3_stable {n a : Nat} (n0 : 0<n) (aB : a<6*n) :
    Stable (6*n) (2*n) (orbit3 n a) := by
  have N : 0<6*n := by omega
  apply stable_of_rotation_perm N (by omega)
  · intro j h
    simp only [orbit3,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact aB
    · exact Nat.mod_lt _ N
    · exact Nat.mod_lt _ N
  · have e : (orbit3 n a).map (fun j=>(j+2*n)%(6*n))=
        [(a+2*n)%(6*n),(a+4*n)%(6*n),a] := by
      simp only [orbit3,List.map_cons,List.map_nil,Nat.mod_add_mod]
      rw [show a+2*n+2*n=a+4*n by omega,show a+4*n+2*n=a+6*n by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt aB]
    rw [e]
    exact (List.perm_append_comm (l₁:=[(a+2*n)%(6*n),(a+4*n)%(6*n)]) (l₂:=[a]))

private theorem stable_append {M s : Nat} {a b : List Nat}
    (ha : Stable M s a) (hb : Stable M s b) : Stable M s (a++b) := by
  intro j jB
  rw [List.count_append,List.count_append,ha j jB,hb j jB]

private theorem stable_perm {M s : Nat} {a b : List Nat} (p : a.Perm b) (ha : Stable M s a) :
    Stable M s b := by
  intro j jB
  rw [← p.count_eq j,← p.count_eq ((j+s)%M)]
  exact ha j jB

private theorem signed_swap_tail (M a b c : Nat) :
    (signed M a b c).Perm (signed M a c b) := by
  have H := List.perm_append_comm (l₁:=[b,M-b]) (l₂:=[c,M-c])
  exact List.Perm.cons a (List.Perm.cons (M-a) H)

theorem folded_orbits_perm {n a : Nat} (a0 : 0<a) (aB : a<3*n) (na2 : a≠2*n) :
    (signed (6*n) a (foldLeft n a) (foldRight n a)).Perm
      (orbit3 n a++orbit3 n (6*n-a)) := by
  have e1 : (a+2*n)%(6*n)=a+2*n := Nat.mod_eq_of_lt (by omega)
  have e5 : (6*n-a+4*n)%(6*n)=4*n-a := by
    rw [wraps_once (show 6*n≤6*n-a+4*n by omega) (show 6*n-a+4*n<2*(6*n) by omega)]
    omega
  by_cases low : a<2*n
  · have l : foldLeft n a=2*n-a := by unfold foldLeft; omega
    have e2 : (a+4*n)%(6*n)=a+4*n := Nat.mod_eq_of_lt (by omega)
    have e4 : (6*n-a+2*n)%(6*n)=2*n-a := by
      rw [wraps_once (show 6*n≤6*n-a+2*n by omega) (show 6*n-a+2*n<2*(6*n) by omega)]
      omega
    by_cases small : a≤n
    · have r : foldRight n a=a+2*n := by unfold foldRight; exact Nat.min_eq_left (by omega)
      rw [l,r]
      simp only [signed,orbit3,List.cons_append,List.nil_append,e1,e2,e4,e5]
      rw [show 6*n-(2*n-a)=a+4*n by omega,show 6*n-(a+2*n)=4*n-a by omega]
      let F : Nat → Nat := fun j=>[a,a+2*n,a+4*n,6*n-a,2*n-a,4*n-a][j]?.getD 0
      exact List.Perm.map F (by decide : ([0,3,4,2,1,5] : List Nat).Perm [0,1,2,3,4,5])
    · have r : foldRight n a=4*n-a := by unfold foldRight; exact Nat.min_eq_right (by omega)
      rw [l,r]
      simp only [signed,orbit3,List.cons_append,List.nil_append,e1,e2,e4,e5]
      rw [show 6*n-(2*n-a)=a+4*n by omega,show 6*n-(4*n-a)=a+2*n by omega]
      let F : Nat → Nat := fun j=>[a,a+2*n,a+4*n,6*n-a,2*n-a,4*n-a][j]?.getD 0
      exact List.Perm.map F (by decide : ([0,3,4,2,5,1] : List Nat).Perm [0,1,2,3,4,5])
  · have l : foldLeft n a=a-2*n := by unfold foldLeft; omega
    have r : foldRight n a=4*n-a := by unfold foldRight; exact Nat.min_eq_right (by omega)
    have e2 : (a+4*n)%(6*n)=a-2*n := by
      rw [wraps_once (show 6*n≤a+4*n by omega) (show a+4*n<2*(6*n) by omega)]
      omega
    have e4 : (6*n-a+2*n)%(6*n)=8*n-a := by
      rw [Nat.mod_eq_of_lt (show 6*n-a+2*n<6*n by omega)]
      omega
    rw [l,r]
    simp only [signed,orbit3,List.cons_append,List.nil_append,e1,e2,e4,e5]
    rw [show 6*n-(a-2*n)=8*n-a by omega,show 6*n-(4*n-a)=a+2*n by omega]
    let F : Nat → Nat := fun j=>[a,a+2*n,a-2*n,6*n-a,8*n-a,4*n-a][j]?.getD 0
    exact List.Perm.map F (by decide : ([0,3,2,4,5,1] : List Nat).Perm [0,1,2,3,4,5])

theorem third_turn_shape_iff {n a b c : Nat}
    (a0 : 0<a) (aB : a<3*n) (b0 : 0<b) (bB : b<3*n) (c0 : 0<c) (cB : c<3*n) :
    Stable (6*n) (2*n) (signed (6*n) a b c) ↔ TriFold n (a,b,c) := by
  refine ⟨third_turn_radius_shape a0 aB b0 bB c0 cB,?_⟩
  intro H
  change a≠n ∧ a≠2*n ∧ ((b=foldLeft n a ∧ c=foldRight n a) ∨
    (b=foldRight n a ∧ c=foldLeft n a)) at H
  obtain ⟨_,na2,e⟩ := H
  have P := folded_orbits_perm a0 aB na2
  have S : Stable (6*n) (2*n) (signed (6*n) a (foldLeft n a) (foldRight n a)) :=
    stable_perm P.symm (stable_append (orbit3_stable (by omega) (by omega))
      (orbit3_stable (by omega) (by omega)))
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact S
  · exact stable_perm (signed_swap_tail _ _ _ _) S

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
