import AWGNWeightedMacroEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

/-- Consequence of nonnegative limiting macro pair scores, for any
positive number of physical blocks per macro group. -/
theorem weighted_macro_pairs_lower_dependent_arity {m d k : Nat} (a : Fin k→Nat) (ha : ∀ i,0<a i)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : (i : Fin k)→Fin (a i)→CentroidBlock m) (rt : CentroidBlock m→Fin k)
    (ret : ∀ i j,rt (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (w : Nat→(i : Fin k)→Fin (a i)→R)
    (w0 : ∀ t i j,0≤w t i j) (w1 : ∀ t i,finSum (w t i)=1)
    (v : Fin k→Fin k→R) (v0 : ∀ i j,i≠j→0≤v i j)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    let M := fun t (i : Fin k)=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (w t i)
    (∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (v i j)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro M hc
  let Z := centroidCodeScaled X T
  have pick t (e : Fin k×Fin k) : ∃ p : Fin (a e.1)×Fin (a e.2),
      dot (M t e.1) (M t e.2)≤dot (Z t (src e.1 p.1)) (Z t (src e.2 p.2)) := by
    obtain ⟨i,j,H⟩ := weighted_centroid_dot_has_pair (fun r=>Z t (src e.1 r))
      (fun r=>Z t (src e.2 r)) (w t e.1) (w t e.2) (ha e.1) (ha e.2) (w0 t _) (w0 t _) (w1 t _) (w1 t _)
    exact ⟨(i,j),H⟩
  let h := fun t (e : Fin k×Fin k) =>
    (src e.1 (Classical.choose (pick t e)).1,src e.2 (Classical.choose (pick t e)).2)
  let I := List.finRange k
  let P := withinList I
  have dup := within_oriented_unique I (List.nodup_finRange k)
  have ne e (em : e∈P) : e.1≠e.2 := (within_pair_mem I e em).2.2 (List.nodup_finRange k)
  have count : 2*P.length+k=k*k := by simpa [I,P] using within_list_count I
  have CR := congrArg (fun a : Nat=>(a:R)) count
  rw [natr_add,natr_mul,natr_mul] at CR
  exact weighted_edge_retraction_energy C hfull reg ho X hX T P h rt dup ne
    (fun t e=>⟨ret _ _,ret _ _⟩) (fun t e _=>⟨mem _ _,mem _ _⟩) (by grind only)
    (fun t e=>dot (M t e.1) (M t e.2)) (fun e=>v e.1 e.2)
    (fun e em=>hc e.1 e.2 (ne e em))
    (PlanarAux.planar_fold_nonneg P _ (fun e em=>v0 e.1 e.2 (ne e em)))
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
