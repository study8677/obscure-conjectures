import AWGNTwelfthSecondMixedFullyClosed
import AWGNTwelfthThreeGroupsTailCount
import AWGNTwelfthRankThreeTwoGuardAfterTriple
import AWGNTwelfthRankThreeOpposedForcesRank
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem rank_three_guard_positive_square {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (i : Fin B.b) : 0<dot (v (B.D i)) (v (B.D i)) := by
  classical
  let U := fun j=>v (B.D j)
  have ge := AwgnFieldProjection.dot_self_nonneg (U i)
  apply Classical.byContradiction
  intro no
  have z := AwgnFieldProjection.dot_self_eq_zero (U i) (by dsimp [U] at ge ⊢;grind only)
  let c : Fin B.b→R := fun j=>if j=i then 1 else 0
  have eq j : coordinates U c j=0 := by
    change finSum (fun j'=>c j'*U j' j)=0
    have F : (fun j'=>c j'*U j' j)=(fun _=>0) := by
      funext j'
      by_cases e : j'=i
      · subst j';rw [z j,AwgnFieldToolkit.mul_zero]
      · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
    rw [F,AwgnFieldProjection.finSum_zero]
  have C := B.dd c eq i
  simp only [c,ite_true] at C
  grind only

set_option maxHeartbeats 4500000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guard_full_profile_energy {m n f h : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+6)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (ht : ∀ t,0<T t) (K : R) (hk : 0≤K)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
    (hq : B.q=3) (hb : B.b=2)
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (hh : h=8) (count : (centroidBlocks C).length=8+f) (dep : B.dependent P)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) := by
  have sp t : 0<(1:R)/T t := inverse_positive_of_positive _ (ht t)
  have ha : B.a=3 := by have H := B.height_count;omega
  have rk i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : (B.k i+B.k j)+B.k k=3 :=
    B.rank_three_two_guard_count_from_sites count hb i j k ij ik jk
  let goal := ∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
    4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
      orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))
  have stab : Nonempty (StableGroupTargetWitness 2 (fun D=>D∈centroidBlocks C) (centroidCodeScaled X T) B.F) → goal := by
    intro ⟨q⟩
    have p := q.energy C full reg ho X hX T B.fm B.fi (by omega) φ φ0 φ1
    simpa only [Nat.add_comm 2 f] using (show ∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t)) from
      ⟨q.σ,q.ss,p⟩)
  have three : Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈centroidBlocks C) (centroidCodeScaled X T) B.F) → goal := by
    intro ⟨q⟩
    exact ⟨q.σ,q.ss,q.energy C full reg ho X hX T B.fm B.fi φ φ0 φ1⟩
  rcases B.rank_three_two_guard_dispatch_after_triple ha hq hb rk P dep hk sp y yL with win|win|win|⟨i,d,r,rp,iz,opp⟩
  · obtain ⟨q⟩ := win
    exact TwoMacroSubtargetWitness.tangent_energy C full reg ho X hX T B.F B.fm B.fi q φ φ0 φ1
  · exact three win
  · exact stab win
  have op : PositivePairCancellation (P.cov i).pk.val (v (B.D d)) := by
    refine ⟨1,r,by grind only,rp,fun a=>?_⟩
    simpa only [Lean.Grind.Semiring.one_mul] using opp a
  rcases B.rank_three_initial_mixed_guard_dispatch hq hb d rk P i iz op hk sp y yL with win|⟨e,I,H,R0,ed,de,ii,ni,rkk,rest⟩
  · exact three win
  have ep := rank_three_guard_positive_square B e
  rcases R0.second_mixed_all_routes_close ii ni rkk e ed de ep iz r rp opp hk sp yL rest with win|win|old|tri
  · exact three win
  · exact stab win
  · exact B.rank_three_two_guard_opposed_energy C full reg ho X hX T ht K hk hq hb P old y yL φ φ0 φ1
  · exact B.rank_three_one_original_guard_triple_energy C full reg ho X hX T ht K hk hq hb P tri y yL φ φ0 φ1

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
