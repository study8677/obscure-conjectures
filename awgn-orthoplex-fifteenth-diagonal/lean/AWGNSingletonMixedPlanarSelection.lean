import AWGNGeneralDimensionalSelector
import AWGNTwoPolarDirectionsProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum_zero_size)
open AwgnFieldToolkit (le_trans)

theorem mixed_planar_bounded_macro_selector {k : Nat}
    (z : Fin (k+1)→Fin 2→R) (p : Fin 2→R)
    (pp : 0<dot p p) (polar : ∀ i,dot p (z i)≤0) :
    ∃ E : List (Fin (k+1)×Fin (k+1)),k*(k-1)≤2*E.length ∧ NoMixedOrientation E ∧
      (∀ e∈E,e.1≠e.2) ∧ 0≤realListSum E (fun e=>dot (z e.1) (z e.2)) := by
  let L := List.finRange (k+1)
  let q := fun j=> -(p j)
  have E : q=(fun j=>(-1:R)*p j) := by funext j;dsimp [q];grind only
  have qp : 0<dot q q := by rw [E,dot_scale_left_real,dot_scale_right_real];grind only
  have qz i : 0≤dot q (z i) := by
    rw [E,dot_scale_left_real]
    have H:=polar i
    grind only
  obtain ⟨y,hy⟩ := halfspace_projection_dot_le z L q qp (fun i _=>qz i)
  obtain ⟨P,C,D,H,mem,score⟩ := all_dimensions_pair_selector y L (List.nodup_finRange _)
  have E' : L.length-1=k := by simp [L]
  rw [E'] at C
  exact ⟨P,C,D,H,le_trans score (real_list_sum_mono P _ _ (fun e he=>hy _ (mem e he).1 _ (mem e he).2))⟩

theorem mixed_planar_two_polar_receivers_nonnegative {k : Nat}
    (z : Fin k→Fin 2→R) (p q : Fin 2→R)
    (pp : 0<dot p p) (cross : dot p q≤0)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (fp : ∀ i,dot p (z i)≤0) (fq : ∀ i,dot q (z i)≤0) :
    ∀ i j,0≤dot (z i) (z j) := by
  let a := fun j=>(-1:R)*p j
  let b := fun j=>(-1:R)*q j
  have neg (x y : Fin 2→R) : dot (fun j=>(-1:R)*x j) (fun j=>(-1:R)*y j)=dot x y := by
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  have aa : dot a a=dot p p := neg p p
  have ab : dot a b=dot p q := neg p q
  have bb : dot b b=dot q q := neg q q
  have az i : 0≤dot a (z i) := by unfold a;rw [dot_scale_left_real];have H:=fp i;grind only
  have bz i : 0≤dot b (z i) := by unfold b;rw [dot_scale_left_real];have H:=fq i;grind only
  obtain ⟨y,h⟩ := two_polar_directions_projection_dot_le (d:=0)
    z (List.finRange k) a b (by rwa [aa]) (by rwa [ab]) (by rwa [aa,ab,bb])
    (fun i _=>az i) (fun i _=>bz i)
  intro i j
  have D := h i (List.mem_finRange i) j (List.mem_finRange j)
  unfold dot at D
  rwa [finSum_zero_size] at D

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
