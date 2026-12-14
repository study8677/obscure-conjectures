import GenericResidualChecks

namespace GeneralOddShell
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000

inductive ResidualCertificate {n : Nat} (S : Int) (T : Fin n→V) (L K : Nat×Nat) : Prop
| identical : L=K→ResidualCertificate S T L K
| gridLeft (W : GridRow n) :
    W.pair.leftLabel=L→W.pair.rightLabel=K→W.ok S T=true→ResidualCertificate S T L K
| gridRight (W : GridRow n) :
    W.pair.leftLabel=K→W.pair.rightLabel=L→W.ok S T=true→ResidualCertificate S T L K
| third (W : ThirdRow n) :
    W.pair.leftLabel=L→W.pair.rightLabel=K→W.x≠W.y→(W.box T).hi<0→ResidualCertificate S T L K
| separated (W : ResidualPair n) :
    W.leftLabel=L→W.rightLabel=K→(W.discBox T).hi<0→ResidualCertificate S T L K

theorem residual_certificate_eliminates {n : Nat} (P : Polygon n)
    (S : Int) (hS : 0<S) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    {A B : Carrier} (ne : A≠B) (C : PairArcData P A B)
    {L K : Nat×Nat} (l : CarrierLabel P A L) (k : CarrierLabel P B K)
    (W : ResidualCertificate S T L K) : False := by
  cases W with
  | identical eq => exact ne (carrier_label_unique l (eq.symm ▸ k))
  | gridLeft G lo ko good =>
    obtain ⟨ab,cd,neq,⟨U⟩⟩ := relabel_arc_pair ne C G.pair (lo.symm ▸ l) (ko.symm ▸ k)
    exact grid_row_excludes_pair P S hS T CV G good ab cd neq U
  | gridRight G lo ko good =>
    obtain ⟨ab,cd,neq,⟨U⟩⟩ := relabel_arc_pair (Ne.symm ne) C.swap G.pair (lo.symm ▸ k) (ko.symm ▸ l)
    exact grid_row_excludes_pair P S hS T CV G good ab cd neq U
  | third G lo ko xy good =>
    obtain ⟨ab,cd,neq,⟨U⟩⟩ := relabel_arc_pair ne C G.pair (lo.symm ▸ l) (ko.symm ▸ k)
    exact third_row_excludes_pair P S hS T CV G ab cd xy good neq U
  | separated G lo ko good =>
    obtain ⟨ab,cd,neq,⟨U⟩⟩ := relabel_arc_pair ne C G (lo.symm ▸ l) (ko.symm ▸ k)
    exact disc_row_excludes_pair P S T CV G ab cd good neq U

def CutHits (u : Cut) (i : Nat) : Prop :=
  (cutL u≤i∧i<cutM u) ∨ (cutK u≤i∧i<cutH u)

def halfBox {n : Nat} (hn : 0<n) (T : Fin n→V) (j : Nat) : V :=
  let q := T ⟨halfIx n j,Nat.mod_lt _ hn⟩
  if j%2=0 then q else ⟨q.x.neg,q.y.neg⟩

theorem halfBox_sound {n : Nat} (P : Polygon n) (hn : 0<n)
    (S : Int) (T : Fin n→V) (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R))) (j : Nat) :
    Covers (halfBox hn T j) ((halfVal P j).scalePow (S:R)) := by
  unfold halfBox halfVal
  dsimp only
  let i : Fin n := ⟨halfIx n j,Nat.mod_lt _ hn⟩
  let q := P.gen.cpow (halfIx n j)
  have C : Covers (T i) (q.scalePow (S:R)) := CV i
  split
  · exact C
  · have X := I.neg_sound C.1
    have Y := I.neg_sound C.2
    have e₁ : (S:R)*(-q.x)=-(q.scalePow (S:R)).x := by simp only [Point.scalePow];grind only
    have e₂ : (S:R)*(-q.y)=-(q.scalePow (S:R)).y := by simp only [Point.scalePow];grind only
    refine ⟨?_,?_⟩
    · change Contains _ ((S:R)*(-q.x))
      rwa [e₁]
    · change Contains _ ((S:R)*(-q.y))
      rwa [e₂]

theorem phase_order_from_boxes {n : Nat} (P : Polygon n) (hn : 0<n)
    (S : Int) (hS : 0<S) (T : Fin n→V)
    (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (ordered : ∀ j<n,(halfBox hn T (j+1)).x.hi<(halfBox hn T j).x.lo) :
    ∀ i j,i<j→j≤n→(halfVal P j).x<(halfVal P i).x := by
  have H : 0<(S:R) := pos_intCast_of_pos S hS
  have adjacent (j : Nat) (jj : j<n) : (halfVal P (j+1)).x<(halfVal P j).x :=
    scaled_lt_cut1155 (S:R) _ _ H
      (disjoint_boxes_order1155 _ _ _ _ (halfBox_sound P hn S T CV (j+1)).1
        (halfBox_sound P hn S T CV j).1 (ordered j jj))
  intro i j
  induction j with
  | zero => intro h;omega
  | succ j ih =>
    intro h Hn
    by_cases I : i=j
    · rw [I]
      exact adjacent _ (by omega)
    · exact Std.lt_trans (adjacent j (by omega)) (ih (by omega) (by omega))

theorem phase_above_from_boxes {n : Nat} (P : Polygon n) (hn : 0<n)
    (S : Int) (hS : 0<S) (T : Fin n→V)
    (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (above : ∀ j,0<j→j<n→0<(halfBox hn T j).y.lo) :
    ∀ j,0<j→j<n→0<(halfVal P j).y := by
  intro j hj jn
  have v := (halfBox_sound P hn S T CV j).2.1
  change ((halfBox hn T j).y.lo:R)≤(S:R)*(halfVal P j).y at v
  have p : 0<((halfBox hn T j).y.lo:R) := pos_intCast_of_pos _ (above j hj jn)
  exact scaled_pos_cut1155 _ _ (pos_intCast_of_pos S hS) (by grind only)

theorem phase_dot_three_from_boxes {n : Nat} (P : Polygon n) (hn : 0<n)
    (S : Int) (hS : 0<S) (T : Fin n→V)
    (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (c3 : 0<(halfBox hn T 3).x.lo) : 0<(halfVal P 3).x := by
  have v := (halfBox_sound P hn S T CV 3).1.1
  change ((halfBox hn T 3).x.lo:R)≤(S:R)*(halfVal P 3).x at v
  have p : 0<((halfBox hn T 3).x.lo:R) := pos_intCast_of_pos _ c3
  exact scaled_pos_cut1155 _ _ (pos_intCast_of_pos S hS) (by grind only)

theorem no_odd_digon_from_checked_rows {n : Nat} (P : Polygon n)
    (odd : n%2=1) (hn : 6<n)
    (S : Int) (hS : 0<S) (T : Fin n→V)
    (CV : ∀ i,Covers (T i) ((P.vert i).scalePow (S:R)))
    (ordered : ∀ j<n,(halfBox (by omega : 0<n) T (j+1)).x.hi<(halfBox (by omega : 0<n) T j).x.lo)
    (above : ∀ j,0<j→j<n→0<(halfBox (by omega : 0<n) T j).y.lo)
    (c3 : 0<(halfBox (by omega : 0<n) T 3).x.lo)
    (cuts : Nat→Nat→Cut)
    (pass : ∀ d e,0<d→d≤e→e≤n/2→genericRootCutOK n S (halfBox (by omega : 0<n) T) d e (cuts d e)=true)
    (residual : ∀ d e i,0<d→d≤e→e≤n/2→i<shellSlots n d e→CutHits (cuts d e) i→
      ResidualCertificate S T (0,d) (normalizedOther n d e i)) :
    ∀ w, away P.carriers w→¬twoBoundaryEdges (regularBoundary P.carriers P.marks w) := by
  intro w wa two
  have n0 : 0<n := by omega
  obtain ⟨d,e,i,dp,de,en,ih,hit,⟨Q⟩⟩ :=
    odd_digon_has_actual_candidate_in_certified_window P odd hn
      (phase_order_from_boxes P n0 S hS T CV ordered)
      (phase_above_from_boxes P n0 S hS T CV above)
      (phase_dot_three_from_boxes P n0 S hS T CV c3)
      S hS (halfBox n0 T) (halfBox_sound P n0 S T CV) cuts pass w wa two
  exact residual_certificate_eliminates P S hS T CV Q.neq Q.pair Q.labelA Q.labelB
    (residual d e i dp de en ih hit)

#print axioms no_odd_digon_from_checked_rows
end GeneralOddShell
