import AWGNPlanarHalfPlaneSelection

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnCompletion (NoMixedOrientation)

theorem positive_dependence_good_star {α : Type} (z : α→Point) (a b c : α)
    (L : List α) (H : PositivePlanarDependence (z a) (z b) (z c)) :
    0≤planarStarSum z a L ∨ 0≤planarStarSum z b L ∨ 0≤planarStarSum z c L := by
  obtain ⟨p,q,r,hp,hq,hr,hm,ex,ey⟩ := H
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

theorem planar_erase_not_mem {α : Type} [DecidableEq α] (L : List α)
    (hn : L.Nodup) (a : α) : a∉L.erase a := by
  by_cases H : a∈L
  · exact (List.nodup_cons.mp ((List.perm_cons_erase H).nodup hn)).1
  · exact fun E=>H (List.erase_subset E)

theorem planar_erase_length {α : Type} [DecidableEq α] (L : List α)
    (a : α) : L.length≤(L.erase a).length+1 := by
  by_cases H : a∈L
  · have E := List.length_erase_of_mem H
    omega
  · rw [List.erase_of_not_mem H]
    omega

theorem planar_triple_outside {α : Type} [DecidableEq α] (L : List α)
    (hn : L.Nodup) (a b c : α) :
    ∃ D : List α, D.Nodup ∧ (∀ i∈D,i∈L) ∧ a∉D ∧ b∉D ∧ c∉D ∧
      L.length≤D.length+3 := by
  let U := L.erase a
  let V := U.erase b
  let D := V.erase c
  have hU := hn.erase a
  have hV := hU.erase b
  have N := hV.erase c
  have da : a∉D := fun H=>planar_erase_not_mem L hn a (List.erase_subset (List.erase_subset H))
  have db : b∉D := fun H=>planar_erase_not_mem U hU b (List.erase_subset H)
  have dc : c∉D := planar_erase_not_mem V hV c
  refine ⟨D,N,fun i H=>List.erase_subset (List.erase_subset (List.erase_subset H)),da,db,dc,?_⟩
  have A : L.length≤U.length+1 := planar_erase_length L a
  have B : U.length≤V.length+1 := planar_erase_length U b
  have C : V.length≤D.length+1 := planar_erase_length V c
  omega

theorem planar_halfplane_pair_count (n p : Nat)
    (H : 2*p+(n-1)=(n-1)*(n-1)) : (n-2)*(n-3)≤2*p := by
  have E : (n-1)*(n-2)=(n-1)*(n-1)-(n-1) := by
    have J : n-2=(n-1)-1 := by omega
    rw [J,Nat.mul_sub_left_distrib,Nat.mul_one]
  have Q := Nat.mul_le_mul (show n-2≤n-1 by omega) (show n-3≤n-2 by omega)
  omega

theorem planar_pair_count_insert (n d p : Nat) (hn : 4≤n) (hd : n≤d+3)
    (hp : ((n-1)-2)*((n-1)-3)≤2*p) : (n-2)*(n-3)≤2*(d+p) := by
  have E : (n-2)*(n-3)=(n-3)*(n-4)+2*(n-3) := by
    have A : n-2=(n-4)+2 := by omega
    calc
      (n-2)*(n-3) = ((n-4)+2)*(n-3) := congrArg (·*(n-3)) A
      _ = (n-3)*(n-4)+2*(n-3) := by rw [Nat.add_mul,Nat.mul_comm (n-4)]
  have M : (n-1)-2=n-3 := by omega
  have N : (n-1)-3=n-4 := by omega
  rw [M,N] at hp
  omega

open Classical in
/-- At least choose(|L|-2,2) different unordered pairs have nonnegative
total dot product. This version avoids discarding excess pairs, which
is not needed for the spherical-code lower bound. -/
theorem planar_general_select {α : Type} (z : α→Point) (L : List α) (hL : L.Nodup) :
    ∃ P : List (α×α), (L.length-2)*(L.length-3)≤2*P.length ∧
      NoMixedOrientation P ∧ (∀ e∈P,e.1≠e.2) ∧
      (∀ e∈P,e.1∈L ∧ e.2∈L) ∧ 0≤planarListSum z P := by
  classical
  generalize EN : L.length=n
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases H : n≤3
    · refine ⟨[],?_,List.Pairwise.nil,by simp,by simp,?_⟩
      · have E : n-3=0 := by omega
        simp [E]
      · simp [planarListSum]
    · have Hn : 4≤n := by omega
      obtain ⟨a,am⟩ : ∃ a,a∈L := by
        cases L with
        | nil => simp at EN; omega
        | cons a L => exact ⟨a,List.mem_cons_self⟩
      rcases planar_finite_dichotomy z L a am with Half|Dep
      · obtain ⟨v,hv,half⟩ := Half
        obtain ⟨P,C,D,E,F,G⟩ := planar_halfplane_select z L hL (by omega) v hv half
        exact ⟨P,planar_halfplane_pair_count _ _ (by simpa [EN] using C),D,E,F,G⟩
      · obtain ⟨b,bm,c,cm,dep⟩ := Dep
        obtain ⟨D,DN,DM,Da,Db,Dc,DL⟩ := planar_triple_outside L hL a b c
        have ins (x : α) (xm : x∈L) (xD : x∉D) (star : 0≤planarStarSum z x D) :
            ∃ P : List (α×α), (L.length-2)*(L.length-3)≤2*P.length ∧
              NoMixedOrientation P ∧ (∀ e∈P,e.1≠e.2) ∧
              (∀ e∈P,e.1∈L ∧ e.2∈L) ∧ 0≤planarListSum z P := by
          let M := L.erase x
          have perm : L.Perm (x::M) := List.perm_cons_erase xm
          have LM : M.length=n-1 := by dsimp [M]; rw [List.length_erase_of_mem xm,EN]
          have xM : x∉M := planar_erase_not_mem L hL x
          have md (i : α) (im : i∈D) : i∈M := by
            have C : i≠x := fun E=>xD (E ▸ im)
            exact (List.mem_erase_of_ne C).mpr (DM i im)
          obtain ⟨P,K,U,V,W,F⟩ := ih (n-1) (by omega) M (hL.erase x) LM
          obtain ⟨Q,LL,QD,QE,QF,QG⟩ :=
            planar_extend_by_star z x D M P DN md xM U V W F star
          refine ⟨Q,?_,QD,QE,?_,QG⟩
          · rw [LL,EN]
            apply planar_pair_count_insert n _ _ Hn (by omega)
            exact K
          · intro e hm
            have E := QF e hm
            exact ⟨perm.symm.subset E.1,perm.symm.subset E.2⟩
        rcases positive_dependence_good_star z a b c D dep with A|B|C
        · simpa [EN] using ins a am Da A
        · simpa [EN] using ins b bm Db B
        · simpa [EN] using ins c cm Dc C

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
