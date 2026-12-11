import AWGNHouseholderCanonicalization
import AWGNListPairedEnergy
import AWGNPlanarFiveGeometry

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnCompletion (NoMixedOrientation oriented_pair_append within_row_oriented)

noncomputable def planarListSum {α : Type} (z : α→Point) (L : List (α×α)) : R :=
  (L.map (fun e=>score (z e.1) (z e.2))).foldr (·+·) 0

noncomputable def planarStarSum {α : Type} (z : α→Point) (x : α) (L : List α) : R :=
  (L.map (fun i=>score (z x) (z i))).foldr (·+·) 0

theorem weighted_planar_stars_balance {α : Type} (z : α→Point) (a b c : α)
    (L : List α) (p q r : R)
    (ex : p*(z a).x+q*(z b).x+r*(z c).x=0)
    (ey : p*(z a).y+q*(z b).y+r*(z c).y=0) :
    p*planarStarSum z a L+q*planarStarSum z b L+r*planarStarSum z c L=0 := by
  induction L with
  | nil => simp [planarStarSum,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]
  | cons i L ih =>
    have Q : p*score (z a) (z i)+q*score (z b) (z i)+r*score (z c) (z i)=0 := by
      have H := congrArg (fun u : R=>u*(z i).x) ex
      have I := congrArg (fun u : R=>u*(z i).y) ey
      unfold score
      grind
    change p*(score (z a) (z i)+planarStarSum z a L)+
      q*(score (z b) (z i)+planarStarSum z b L)+
      r*(score (z c) (z i)+planarStarSum z c L)=0
    grind

theorem positive_support_of_three_has_good_star {α : Type} (z : α→Point) (a b c : α)
    (L : List α) (p q r : R) (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hm : p+q+r=1)
    (ex : p*(z a).x+q*(z b).x+r*(z c).x=0)
    (ey : p*(z a).y+q*(z b).y+r*(z c).y=0) :
    0≤planarStarSum z a L ∨ 0≤planarStarSum z b L ∨ 0≤planarStarSum z c L := by
  have H := weighted_planar_stars_balance z a b c L p q r ex ey
  by_cases ha : 0≤planarStarSum z a L
  · exact Or.inl ha
  by_cases hb : 0≤planarStarSum z b L
  · exact Or.inr (Or.inl hb)
  by_cases hc : 0≤planarStarSum z c L
  · exact Or.inr (Or.inr hc)
  · exfalso
    have A := AwgnFieldToolkit.mul_nonneg hp (show 0≤ -planarStarSum z a L by grind)
    have B := AwgnFieldToolkit.mul_nonneg hq (show 0≤ -planarStarSum z b L by grind)
    have C := AwgnFieldToolkit.mul_nonneg hr (show 0≤ -planarStarSum z c L by grind)
    by_cases P : 0<p
    · have G := AwgnFieldToolkit.mul_pos P (show 0< -planarStarSum z a L by grind)
      grind
    by_cases Q : 0<q
    · have G := AwgnFieldToolkit.mul_pos Q (show 0< -planarStarSum z b L by grind)
      grind
    · have G := AwgnFieldToolkit.mul_pos (show 0<r by grind) (show 0< -planarStarSum z c L by grind)
      grind

/-- Adding a nonnegative external star to a selector on the deleted list
preserves uniqueness of unordered pairs and adds precisely its degree. -/
theorem planar_extend_by_star {α : Type} (z : α→Point) (x : α)
    (D L : List α) (P : List (α×α))
    (nd : D.Nodup) (hD : ∀ i∈D,i∈L) (hx : x∉L)
    (dup : NoMixedOrientation P) (ne : ∀ e∈P,e.1≠e.2)
    (mem : ∀ e∈P,e.1∈L ∧ e.2∈L)
    (sP : 0≤planarListSum z P) (sD : 0≤planarStarSum z x D) :
    ∃ Q : List (α×α),Q.length=D.length+P.length ∧
      NoMixedOrientation Q ∧ (∀ e∈Q,e.1≠e.2) ∧
      (∀ e∈Q,e.1∈x::L ∧ e.2∈x::L) ∧ 0≤planarListSum z Q := by
  let S := D.map (fun i=>(x,i))
  have Sno : NoMixedOrientation S := within_row_oriented x D nd (fun h=>hx (hD x h))
  have one (e : α×α) (h : e∈S) : e.1=x ∧ e.2∈L := by
    obtain ⟨i,hi,E⟩ := List.mem_map.mp h
    subst e
    exact ⟨rfl,hD i hi⟩
  refine ⟨S++P,by simp [S],oriented_pair_append _ _ Sno dup ?_,?_,?_,?_⟩
  · intro e he f hf
    have E := (one e he).1
    have F := mem f hf
    constructor
    · intro G
      have J := congrArg Prod.fst G
      exact hx (by rw [←E,J]; exact F.1)
    · intro G
      have J : e.1 = f.2 := congrArg Prod.fst G
      exact hx (by rw [←E,J]; exact F.2)
  · intro e h
    rcases List.mem_append.mp h with h|h
    · intro E
      have J := one e h
      exact hx (by rw [←J.1,E];exact J.2)
    · exact ne e h
  · intro e h
    rcases List.mem_append.mp h with h|h
    · have J := one e h
      exact ⟨List.mem_cons.mpr (Or.inl J.1),List.mem_cons.mpr (Or.inr J.2)⟩
    · have J := mem e h
      exact ⟨List.mem_cons.mpr (Or.inr J.1),List.mem_cons.mpr (Or.inr J.2)⟩
  · have E : planarListSum z (S++P)=planarStarSum z x D+planarListSum z P := by
      have F : planarListSum z S=planarStarSum z x D := by simp [planarListSum,planarStarSum,S,List.map_map,Function.comp_def]
      rw [←F]
      unfold planarListSum
      rw [List.map_append]
      induction S with
      | nil => simp [AwgnFieldToolkit.zero_add]
      | cons e S ih =>
        simp only [List.cons_append,List.map_cons,List.foldr_cons]
        rw [ih]
        grind
    rw [E]
    grind

end AwgnCompletion.PlanarAux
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
