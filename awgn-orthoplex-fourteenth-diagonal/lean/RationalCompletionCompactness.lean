import RationalCompletionCompleteness

namespace AwgnCompletion

local notation "R" => RatCompletion

open AwgnBisection (StrictSteps dyadicWidth dyadic_eventually_small finite_rational_cube_subsequence
  strict_steps_ge_id)

theorem unit_cube_sequential_compactness {d : Nat} (x : Nat→Fin d→R)
    (h : ∀ n i, -(1:R)≤x n i ∧ x n i≤1) :
    ∃ s : Nat→Nat, StrictSteps s ∧ ∃ y : Fin d→R,
      ∀ i, RealConverges (fun n=>x (s n) i) (y i) := by
  let q (n : Nat) (i : Fin d) := rationalApproxSeq (fun j=>x j i) n
  let qh (n : Nat) (i : Fin d) := q n i / 2
  have hq (n : Nat) (i : Fin d) : -(2:Rat)≤q n i ∧ q n i≤2 := by
    have hδ : dyadicWidth 1 n≤1 := dyadic_mono (Nat.zero_le n)
    have hδ' : ofRat (dyadicWidth 1 n) ≤ (1:R) := (rat_le_iff _ _).mpr hδ
    have hi := h n i
    have H := rationalApproxSeq_bounds (fun j=>x j i) n
    change x n i-ofRat (q n i) < ofRat (dyadicWidth 1 n) ∧
      ofRat (q n i)-x n i < ofRat (dyadicWidth 1 n) at H
    have hp : ofRat (2:Rat) = (1:R)+1 := by
      calc
        ofRat (2:Rat)=ofRat ((1:Rat)+1) := congrArg ofRat (by grind)
        _ = _ := ofRat_add 1 1
    have hn : ofRat (-(2:Rat)) = -((1:R)+1) := by rw [ofRat_neg,hp]
    constructor
    · apply (rat_le_iff _ _).mp
      rw [hn]
      grind
    · apply (rat_le_iff _ _).mp
      rw [hp]
      grind
  have hqh : ∀ n i, -1≤qh n i ∧ qh n i≤1 := by
    intro n i
    have Q := hq n i
    change -1 ≤ q n i / 2 ∧ q n i / 2 ≤ 1
    grind
  obtain ⟨s,hs,H⟩ := finite_rational_cube_subsequence qh hqh
  have hc (i : Fin d) : CauchyRat (fun n=>q (s n) i) := by
    intro ε he
    have hp : 0<ε/2 := by grind
    obtain ⟨N,hN⟩ := dyadic_eventually_small 2 (ε/2) hp
    refine ⟨N,?_⟩
    intro a b ha hb
    have K := H N a b ha hb i
    change q (s a) i / 2 - q (s b) i / 2 ≤ dyadicWidth 2 N at K
    change q (s a) i - q (s b) i < ε
    grind
  let y (i : Fin d) : R := Quotient.mk cauchySetoid ⟨fun n=>q (s n) i,hc i⟩
  refine ⟨s,hs,y,?_⟩
  intro i
  apply limits_by_approximation (fun n=>x (s n) i) (fun n=>q (s n) i) (hc i)
  intro ε he
  obtain ⟨e,hpe,hlt⟩ := embedded_positive_lower_bound ε he
  obtain ⟨M,H⟩ := dyadic_tail e hpe
  refine ⟨M,?_⟩
  intro n hn
  have hsN := Nat.le_trans hn (strict_steps_ge_id s hs n)
  have G := rationalApproxSeq_bounds (fun j=>x j i) (s n)
  change x (s n) i-ofRat (q (s n) i)<ofRat (dyadicWidth 1 (s n)) ∧
    ofRat (q (s n) i)-x (s n) i<ofRat (dyadicWidth 1 (s n)) at G
  have K := (rat_lt_iff _ _).mpr (H (s n) hsN)
  exact ⟨lt_trans G.1 (lt_trans K hlt),lt_trans G.2 (lt_trans K hlt)⟩

theorem cofinite_all_coordinates {d : Nat} (p : Nat→Fin d→Prop)
    (h : ∀ i, ∃ N, ∀ n, N≤n → p n i) :
    ∃ N, ∀ n, N≤n → ∀ i, p n i := by
  induction d with
  | zero =>
    exact ⟨0,fun _ _ i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨N,H⟩ := h 0
    obtain ⟨M,J⟩ := ih (fun n i => p n i.succ) (fun i => h i.succ)
    refine ⟨max N M,?_⟩
    intro n hn i
    refine Fin.cases ?_ (fun j=> ?_) i
    · exact H n (Nat.le_trans (Nat.le_max_left _ _) hn)
    · exact J n (Nat.le_trans (Nat.le_max_right _ _) hn) j

theorem unit_cube_uniform_modulus {d : Nat} (x : Nat→Fin d→R)
    (h : ∀ n i, -(1:R)≤x n i ∧ x n i≤1) :
    ∃ s : Nat→Nat, StrictSteps s ∧ ∃ y : Fin d→R,
      ∀ ε : R, 0<ε → ∃ N, ∀ n, N≤n → ∀ i,
        x (s n) i-y i<ε ∧ y i-x (s n) i<ε := by
  obtain ⟨s,hs,y,H⟩ := unit_cube_sequential_compactness x h
  refine ⟨s,hs,y,?_⟩
  intro ε he
  exact cofinite_all_coordinates _ (fun i => H i ε he)

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
