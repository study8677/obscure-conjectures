import AWGNWeightedMacroEnergy
import AWGNDynamicWeightedEdgeEnergy
import AWGNGeneralDimensionalSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

/-- A different physical representative may be chosen for each selected
macro edge at each time; the retraction guarantees unordered uniqueness. -/
theorem eventual_selected_weighted_macro_pairs_lower {m d k n a : Nat} (ha : 0<a)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : Fin n→Fin a→CentroidBlock m) (rt : CentroidBlock m→Fin n)
    (ret : ∀ i j,rt (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (w : Nat→Fin n→Fin a→R)
    (w0 : ∀ t i j,0≤w t i j) (w1 : ∀ t i,finSum (w t i)=1)
    (P : Nat→List (Fin n×Fin n)) (dup : ∀ t,NoMixedOrientation (P t)) (ne : ∀ t e,e∈P t→e.1≠e.2)
    (count : ∀ t,4*((k:R)*(k:R)-(k:R))≤8*((P t).length:R))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let M := fun t (i : Fin n)=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (w t i)
    (∀ δ:R,0<δ→∃ N,∀ t,N≤t→-δ≤((P t).map (fun e=>dot (M t e.1) (M t e.2))).foldr (·+·) 0) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro M hc
  let Z := centroidCodeScaled X T
  have pick t (e : Fin n×Fin n) : ∃ p : Fin a×Fin a,
      dot (M t e.1) (M t e.2)≤dot (Z t (src e.1 p.1)) (Z t (src e.2 p.2)) := by
    obtain ⟨i,j,H⟩ := weighted_centroid_dot_has_pair (fun r=>Z t (src e.1 r))
      (fun r=>Z t (src e.2 r)) (w t e.1) (w t e.2) ha ha (w0 t _) (w0 t _) (w1 t _) (w1 t _)
    exact ⟨(i,j),H⟩
  let f := fun t (e : Fin n×Fin n) =>
    (src e.1 (Classical.choose (pick t e)).1,src e.2 (Classical.choose (pick t e)).2)
  exact eventual_weighted_edge_retraction_energy C hfull reg ho X hX T P f rt dup ne
    (fun t e=>⟨ret _ _,ret _ _⟩) (fun t e _=>⟨mem _ _,mem _ _⟩) count
    (fun t e=>dot (M t e.1) (M t e.2)) hc
    (fun t e _=>Classical.choose_spec (pick t e)) φ φ0 φ1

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
