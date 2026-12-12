import NonselfFibres

namespace A238822Even.ResidueLift
open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius TreeReduction FiniteRelations
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

def selfShift (t : Nat) : Nat := if t=0 then 0 else 1
def pairAt (m shift j : Nat) : List Nat := [j,(2*m-shift-j)%m]

theorem selfShift_small (t : Nat) : selfShift t<2 := by
  unfold selfShift
  split <;> decide

private theorem norm_append (q t : Nat) (a b : List Nat) :
    normalizedTerms q t (a++b)=normalizedTerms q t a++normalizedTerms q t b := by
  induction a with
  | nil => rfl
  | cons z zs ih =>
    by_cases e : z%q=t <;> simp [normalizedTerms,e,ih]

private theorem self_pair_div {q m r : Nat} (hq : 0<q) (r0 : 0<r) (rB : r<q*m) :
    (q*m-r)/q=(2*m-selfShift (r%q)-r/q)%m := by
  have jB : r/q<m := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using rB)
  by_cases h : r%q=0
  · rw [(conjugate_zero_residue hq rB h).2,selfShift,ite_eq_left h]
    have rdiv : 0<r/q := by
      have dr := Nat.mod_add_div r q
      rw [h,Nat.zero_add] at dr
      by_cases z : r/q=0
      · rw [z,Nat.mul_zero] at dr
        omega
      · exact Nat.pos_of_ne_zero z
    rw [show 2*m-0-r/q=m+(m-r/q) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  · rw [(conjugate_nonzero_residue hq rB h).2,selfShift,ite_eq_right h]
    have hLt : m-1-r/q<m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt jB) (by decide : 0<1))
    rw [show 2*m-1-r/q=m+(m-1-r/q) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hLt]

theorem self_pair_fibre {q m r t : Nat} (hq : 0<q) (r0 : 0<r) (rB : r<q*m)
    (self : conjugateLabel q (r%q)=r%q) :
    normalizedTerms q t [r,q*m-r]=
      if r%q=t then pairAt m (selfShift t) (r/q) else [] := by
  have label : (q*m-r)%q=r%q := (label_reflect hq rB).trans self
  by_cases h : r%q=t
  · have dj := self_pair_div hq r0 rB
    rw [h] at dj
    simp [normalizedTerms,label,h,pairAt,dj]
  · simp [normalizedTerms,label,h]

theorem self_fibre_formula {q m a b c t : Nat}
    (hq : 0<q) (a0 : 0<a) (aB : a<q*m) (b0 : 0<b) (bB : b<q*m)
    (c0 : 0<c) (cB : c<q*m)
    (aS : conjugateLabel q (a%q)=a%q) (bS : conjugateLabel q (b%q)=b%q)
    (cS : conjugateLabel q (c%q)=c%q) :
    normalizedTerms q t (signed (q*m) a b c) =
      (if a%q=t then pairAt m (selfShift t) (a/q) else []) ++
      (if b%q=t then pairAt m (selfShift t) (b/q) else []) ++
      (if c%q=t then pairAt m (selfShift t) (c/q) else []) := by
  have E : signed (q*m) a b c=([a,q*m-a]++[b,q*m-b])++[c,q*m-c] := rfl
  rw [E,norm_append,norm_append,self_pair_fibre hq a0 aB aS,
    self_pair_fibre hq b0 bB bS,self_pair_fibre hq c0 cB cS]

def ExceptionalFibre (q d a b c : Nat) : Prop :=
  d=5 ∧ a%q=0 ∧ b%q=0 ∧ c%q=0 ∧
    (bagSame 30 (pairTriple 30 0 (a/q) (b/q) (c/q)) ex0=true ∨
     bagSame 30 (pairTriple 30 0 (a/q) (b/q) (c/q)) ex15=true)

theorem allself_stable_or_exceptional {q d a b c : Nat} (hq : 0<q) (hd : d=1∨d=5)
    (a0 : 0<a) (aN : a<q*(6*d)) (b0 : 0<b) (bN : b<q*(6*d))
    (c0 : 0<c) (cN : c<q*(6*d))
    (aS : conjugateLabel q (a%q)=a%q) (bS : conjugateLabel q (b%q)=b%q)
    (cS : conjugateLabel q (c%q)=c%q)
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : ∀ t, t<q → sumR (normalizedTerms q t (signed (q*(6*d)) a b c)) (fun j => x^j)=0) :
    Stable (q*(6*d)) (q*((6*d)/2)) (signed (q*(6*d)) a b c) ∨
    Stable (q*(6*d)) (q*((6*d)/3)) (signed (q*(6*d)) a b c) ∨
    ExceptionalFibre q d a b c := by
  let m := 6*d
  let xs := signed (q*m) a b c
  let F (t : Nat) := normalizedTerms q t xs
  have m0 : 0<m := by dsimp [m]; omega
  have aJ : a/q<m := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.mul_comm m q]
    exact aN
  have bJ : b/q<m := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.mul_comm m q]
    exact bN
  have cJ : c/q<m := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.mul_comm m q]
    exact cN
  have formula (t : Nat) :
      F t = (if a%q=t then pairAt m (selfShift t) (a/q) else []) ++
      (if b%q=t then pairAt m (selfShift t) (b/q) else []) ++
      (if c%q=t then pairAt m (selfShift t) (c/q) else []) :=
    self_fibre_formula hq a0 aN b0 bN c0 cN aS bS cS
  by_cases same : a%q=b%q ∧ a%q=c%q
  · let t := a%q
    have tB : t<q := Nat.mod_lt _ hq
    have ft : F t=pairTriple m (selfShift t) (a/q) (b/q) (c/q) := by
      rw [formula,ite_eq_left (show a%q=t from rfl),ite_eq_left same.1.symm,ite_eq_left same.2.symm]
      rfl
    have no (v : Nat) (hv : v≠t) : F v=[] := by
      rw [formula,ite_eq_right (show a%q≠v from Ne.symm hv),
        ite_eq_right (show b%q≠v from fun e=>hv (e.symm.trans same.1.symm)),
        ite_eq_right (show c%q≠v from fun e=>hv (e.symm.trans same.2.symm))]
      rfl
    have H : sumR (F t) (fun j => x^j)=0 := hz t tB
    rw [ft] at H
    have cert := self_root_necessity d (selfShift t) (a/q) (b/q) (c/q) hd
      (selfShift_small _) aJ bJ cJ x hx hInt dom H
    simp only [explained,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at cert
    rcases cert with (pair|tri)|⟨⟨eq,sh⟩,h⟩
    · left
      apply lift_stability hq m0
      intro v _
      change Stable m (m/2) (F v)
      by_cases h : v=t
      · subst v
        rw [ft]
        exact stable_of_check pair
      · rw [no v h]
        exact empty_stable _ _
    · right; left
      apply lift_stability hq m0
      intro v _
      change Stable m (m/3) (F v)
      by_cases h : v=t
      · subst v
        rw [ft]
        exact stable_of_check tri
      · rw [no v h]
        exact empty_stable _ _
    · right; right
      have d5 : d=5 := by omega
      have t0 : t=0 := by
        by_cases ht : t=0
        · exact ht
        · have e : selfShift t=1 := ite_eq_right ht
          omega
      subst d
      rw [show selfShift t=0 by simp [selfShift,t0]] at h
      exact ⟨rfl,t0,same.1.symm.trans t0,same.2.symm.trans t0,h⟩
  · left
    apply lift_stability hq m0
    intro v hv
    change Stable m (m/2) (F v)
    have z : sumR (F v) (fun j => x^j)=0 := hz v hv
    have one (i : Nat) (iB : i<m) (h : F v=pairAt m (selfShift v) i) :
        Stable m (m/2) (F v) := by
      rw [h] at z ⊢
      exact stable_pair_from_table d i _ hd iB (Nat.mod_lt _ m0) x hx hInt dom z
    have two (i j : Nat) (iB : i<m) (jB : j<m)
        (h : F v=pairAt m (selfShift v) i++pairAt m (selfShift v) j) :
        Stable m (m/2) (F v) := by
      have H : F v=pairDouble m (selfShift v) i j := h
      rw [H] at z ⊢
      exact stable_quad_from_table d (selfShift v) i j hd (selfShift_small _) iB jB x hx hInt dom z
    by_cases h1 : a%q=v <;> by_cases h2 : b%q=v <;> by_cases h3 : c%q=v
    · exact (same ⟨h1.trans h2.symm,h1.trans h3.symm⟩).elim
    · apply two (a/q) (b/q) aJ bJ
      rw [formula,ite_eq_left h1,ite_eq_left h2,ite_eq_right h3,List.append_nil]
    · apply two (a/q) (c/q) aJ cJ
      rw [formula,ite_eq_left h1,ite_eq_right h2,ite_eq_left h3,List.append_nil]
    · apply one (a/q) aJ
      rw [formula,ite_eq_left h1,ite_eq_right h2,ite_eq_right h3,List.append_nil,List.append_nil]
    · apply two (b/q) (c/q) bJ cJ
      rw [formula,ite_eq_right h1,ite_eq_left h2,ite_eq_left h3,List.nil_append]
    · apply one (b/q) bJ
      rw [formula,ite_eq_right h1,ite_eq_left h2,ite_eq_right h3,List.nil_append,List.append_nil]
    · apply one (c/q) cJ
      rw [formula,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,List.nil_append,List.nil_append]
    · rw [formula,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3]
      exact empty_stable _ _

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
