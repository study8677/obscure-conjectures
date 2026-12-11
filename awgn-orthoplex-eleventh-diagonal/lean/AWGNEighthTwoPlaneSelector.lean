import AWGNFourDimensionalMixedSelectors

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent)

def HasTargetDotEdges {d n : Nat} (k : Nat)
    (M : Nat→Fin n→Fin d→R) : Prop :=
  ∃ E : List (Fin n×Fin n), k*(k-1)≤2*E.length ∧
    NoMixedOrientation E ∧ (∀ e∈E,e.1≠e.2) ∧
    ∃ scores : Fin n×Fin n→R,
      (∀ e∈E,RealConverges (fun t=>dot (M t e.1) (M t e.2)) (scores e)) ∧
      0≤realListSum E scores

theorem target_dot_edges_of_compression {d r n : Nat}
    (M : Nat→Fin n→Fin d→R) (Z : Fin n→Fin r→R)
    (scores : Fin n×Fin n→R)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (scores (i,j)))
    (dom : ∀ i j,i≠j→dot (Z i) (Z j)≤scores (i,j)) :
    HasTargetDotEdges (n-r) M := by
  obtain ⟨E,C,D,N,_,S⟩ := all_dimensions_pair_selector Z (List.finRange n) (List.nodup_finRange _)
  rw [List.length_finRange] at C
  refine ⟨E,C,D,N,scores,fun e h=>lim _ _ (N e h),?_⟩
  exact AwgnFieldToolkit.le_trans S (real_list_sum_mono E _ _ (fun e h=>dom _ _ (N e h)))

theorem two_bounded_macros_two_plane {d k : Nat}
    (M : Nat→Fin (k+2)→Fin d→R) (b : Fin (k+2)→Fin 2→R)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  have A := target_dot_edges_of_compression M b (fun e=>dot (b e.1) (b e.2))
    lim (fun _ _ _=>AwgnFieldToolkit.le_refl)
  rwa [show k+2-2=k by omega] at A

theorem one_bounded_macro_two_plane_halfspace {d k : Nat}
    (M : Nat→Fin (k+1)→Fin d→R) (b : Fin (k+1)→Fin 2→R)
    (q : Fin 2→R) (qp : 0<dot q q)
    (side : ∀ i,0≤dot q (b i))
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  obtain ⟨y,P⟩ := halfspace_projection_dot_le b (List.finRange (k+1)) q qp (fun i _=>side i)
  have A := target_dot_edges_of_compression M y (fun e=>dot (b e.1) (b e.2)) lim
    (fun i j _=>P i (List.mem_finRange i) j (List.mem_finRange j))
  rwa [show k+1-1=k by omega] at A

theorem two_independent_polar_directions_two_plane {d k : Nat}
    (M : Nat→Fin k→Fin d→R) (b : Fin k→Fin 2→R)
    (W : Fin 2→Fin 2→R) (wi : CoordinateIndependent W)
    (wn : ∀ i j,i≠j→dot (W i) (W j)≤0)
    (pol : ∀ i j,dot (W i) (b j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  obtain ⟨y,P⟩ := polar_projection_compress_dominance (p:=2) (d:=0) W wi wn b pol
  have A := target_dot_edges_of_compression M y (fun e=>dot (b e.1) (b e.2)) lim (fun i j _=>P i j)
  rwa [Nat.sub_zero] at A

theorem one_bounded_macro_one_line {d k : Nat}
    (M : Nat→Fin (k+1)→Fin d→R) (b : Fin (k+1)→Fin 1→R)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  have A := target_dot_edges_of_compression M b (fun e=>dot (b e.1) (b e.2))
    lim (fun _ _ _=>AwgnFieldToolkit.le_refl)
  rwa [show k+1-1=k by omega] at A

theorem one_polar_direction_one_line {d k : Nat}
    (M : Nat→Fin k→Fin d→R) (b : Fin k→Fin 1→R)
    (q : Fin 1→R) (qp : 0<dot q q)
    (side : ∀ i,0≤dot q (b i))
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  obtain ⟨y,P⟩ := halfspace_projection_dot_le b (List.finRange k) q qp (fun i _=>side i)
  have A := target_dot_edges_of_compression M y (fun e=>dot (b e.1) (b e.2)) lim
    (fun i j _=>P i (List.mem_finRange i) j (List.mem_finRange j))
  rwa [Nat.sub_zero] at A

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
