import AWGNWeightedDegenerateThreeDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank orthogBlocks countSites)

/-- The codimension-two argument only needs the rank and all-singular
split. In particular, it does not assume that the large block is a
single triangle, nor that there is only one large block. -/
theorem all_singular_codimension_two_lower {m n k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (hRank : C.singularCount=k+2)
    (X : Nat→Fin m→Fin (n+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply all_singular_weighted_residual_reduction hk C hfull reg ho hKept hRank X hX T hT ht K cap φ φ0 φ1 ?_ hu
  intro Y U hY hU hUp cu uu w ω v w0 ω0 hw hv mass finite res
  rcases weighted_opposite_or_three_four_dispatch hk C hfull reg ho hKept hRank
    Y hY U hU hUp K hk0 cu w ω v w0 hw hv mass finite φ φ0 φ1 res with low|rem
  · exact low
  · rcases weighted_spanning_three_or_degenerate_four_dispatch hk C hfull reg ho hKept hRank
      Y hY U hU hUp K hk0 cu w ω v w0 hw hv mass finite φ φ0 φ1 rem with low|hard
    · exact low
    · rcases weighted_four_or_degenerate_three_dispatch C hfull reg ho hKept hRank
        Y hY U hU hUp K hk0 cu w ω v w0 hw hv mass finite φ φ0 φ1 hard with low|last
      · exact low
      · exact weighted_degenerate_three_dispatch C hfull reg ho hKept hRank
          Y hY U hU hUp K hk0 cu w ω v w0 hw hv mass finite φ φ0 φ1 last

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
