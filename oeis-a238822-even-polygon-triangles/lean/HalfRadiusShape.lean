import RadiusHalfCounts
import OppositeRadii

namespace A238822Even.ResidueLift

def Reflects (M : Nat) (r : List Nat) : Prop :=
  ∀ k, k<M → r.count k=r.count (M-k)

private theorem reflects_append {M : Nat} {a b : List Nat}
    (ha : Reflects M a) (hb : Reflects M b) : Reflects M (a++b) := by
  intro k hk
  rw [List.count_append,List.count_append,ha k hk,hb k hk]

private theorem reflects_cancel {M : Nat} {a b : List Nat}
    (hab : Reflects M (a++b)) (ha : Reflects M a) : Reflects M b := by
  intro k hk
  have E := hab k hk
  rw [List.count_append,List.count_append,ha k hk] at E
  exact Nat.add_left_cancel E

private theorem reflects_perm {M : Nat} {a b : List Nat} (p : a.Perm b) (h : Reflects M a) :
    Reflects M b := by
  intro k hk
  rw [← p.count_eq k,← p.count_eq (M-k)]
  exact h k hk

private theorem reflected_mem {M k : Nat} {a : List Nat}
    (h : Reflects M a) (hk : k<M) (mem : k∈a) : M-k∈a := by
  apply List.count_pos_iff.mp
  rw [← h k hk]
  exact List.count_pos_iff.mpr mem

private theorem central_reflects {M a : Nat} (h : a+a=M) : Reflects M [a] := by
  intro k hk
  have e : a=k ↔ a=M-k := by omega
  simp only [List.count_cons,List.count_nil,Nat.zero_add,beq_iff_eq,e]

private theorem complementary_reflects {M a b : Nat} (h : a+b=M) :
    Reflects M [a,b] := by
  intro k hk
  have e : a=k ↔ b=M-k := by omega
  have f : b=k ↔ a=M-k := by omega
  simp only [List.count_cons,List.count_nil,Nat.zero_add,beq_iff_eq,e,f,Nat.add_comm]

private theorem one_central {M a : Nat} (aB : a<M) (h : Reflects M [a]) : a+a=M := by
  have e := reflected_mem h aB (List.mem_cons_self : a∈[a])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  omega

private theorem two_complementary {M a b : Nat} (aB : a<M) (bB : b<M)
    (h : Reflects M [a,b]) : a+b=M := by
  have e := reflected_mem h aB (List.mem_cons_self : a∈[a,b])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e
  · have hc : a+a=M := by omega
    have hb : Reflects M [b] := reflects_cancel (a := [a]) h (central_reflects hc)
    have H := one_central bB hb
    omega
  · omega

theorem half_turn_radius_shape {k a b c : Nat}
    (aB : a<6*k) (bB : b<6*k) (cB : c<6*k)
    (h : Stable (2*(6*k)) (6*k) (signed (2*(6*k)) a b c)) :
    Opposite k (a,b,c) := by
  change (a=3*k ∧ b+c=6*k) ∨ (b=3*k ∧ a+c=6*k) ∨ (c=3*k ∧ a+b=6*k)
  have hh : Reflects (6*k) [a,b,c] := half_turn_implies_radius_reflection aB bB cB h
  have e := reflected_mem hh aB (List.mem_cons_self : a∈[a,b,c])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with e|e|e
  · have hc : a+a=6*k := by omega
    have H : Reflects (6*k) [b,c] := reflects_cancel (a := [a]) hh (central_reflects hc)
    exact Or.inl ⟨by omega,two_complementary bB cB H⟩
  · have hc : a+b=6*k := by omega
    have H : Reflects (6*k) [c] := reflects_cancel (a := [a,b]) hh (complementary_reflects hc)
    have H' := one_central cB H
    exact Or.inr (Or.inr ⟨by omega,hc⟩)
  · have hc : a+c=6*k := by omega
    have p : [a,b,c].Perm [a,c,b] := List.Perm.cons a (List.Perm.swap c b [])
    have H : Reflects (6*k) [b] := reflects_cancel (a := [a,c])
      (reflects_perm p hh) (complementary_reflects hc)
    have H' := one_central bB H
    exact Or.inr (Or.inl ⟨by omega,hc⟩)

theorem half_turn_of_reflects {M a b c : Nat}
    (aB : a<M) (bB : b<M) (cB : c<M) (h : Reflects M [a,b,c]) :
    Stable (2*M) M (signed (2*M) a b c) := by
  intro k hk
  by_cases e : k<M
  · rw [Nat.mod_eq_of_lt (show k+M<2*M by omega),Nat.add_comm k M,
      raw_count_low aB bB cB e,raw_count_high aB bB cB e]
    exact h k e
  · let j := k-M
    have jB : j<M := by dsimp [j]; omega
    have E : k=M+j := by dsimp [j]; omega
    have rot : (k+M)%(2*M)=j := by
      rw [show k+M=2*M+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega : j<2*M)]
    rw [rot,E,raw_count_low aB bB cB jB,raw_count_high aB bB cB jB]
    exact (h j jB).symm

theorem half_turn_shape_iff {k a b c : Nat} (aB : a<6*k) (bB : b<6*k) (cB : c<6*k) :
    Stable (2*(6*k)) (6*k) (signed (2*(6*k)) a b c) ↔ Opposite k (a,b,c) := by
  refine ⟨half_turn_radius_shape aB bB cB,?_⟩
  intro H
  apply half_turn_of_reflects aB bB cB
  change (a=3*k ∧ b+c=6*k) ∨ (b=3*k ∧ a+c=6*k) ∨ (c=3*k ∧ a+b=6*k) at H
  rcases H with ⟨e,h⟩|⟨e,h⟩|⟨e,h⟩
  · exact reflects_append (central_reflects (by omega : a+a=6*k)) (complementary_reflects h)
  · have p : [b,a,c].Perm [a,b,c] := List.Perm.swap a b [c]
    exact reflects_perm p (reflects_append (central_reflects (by omega : b+b=6*k))
      (complementary_reflects h))
  · have p : [a,b,c].Perm [c,a,b] :=
      (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])
    exact reflects_perm p.symm (reflects_append (central_reflects (by omega : c+c=6*k))
      (complementary_reflects h))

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
