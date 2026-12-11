import AWGNTwelfthRankThreeOneGuardTripleTerminal
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem another_of_three {q : Nat} (hq : q=3) (i j : Fin q) (ne : i≠j) : ∃ k : Fin q,k≠i ∧ k≠j := by
  have n : i.val≠j.val := fun e=>ne (Fin.ext e)
  let k₀ := 3-i.val-j.val
  have bounds : k₀<q := by have a:=i.isLt;have b:=j.isLt;dsimp [k₀];omega
  let k : Fin q := ⟨k₀,bounds⟩
  refine ⟨k,?_,?_⟩
  · intro e
    have e' : k₀=i.val := congrArg Fin.val e
    have a:=i.isLt
    have b:=j.isLt
    dsimp [k₀] at e'
    omega
  · intro e
    have e' : k₀=j.val := congrArg Fin.val e
    have a:=i.isLt
    have b:=j.isLt
    dsimp [k₀] at e'
    omega

def TenthLowFamilyLabelsSixResidual.hasOneOriginalGuardTriple {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
    ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)) ∧
      CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)))

private theorem original_guard_positive_square {m n f h : Nat}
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

set_option maxHeartbeats 1300000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_one_original_guard_triple_energy {m n f h : Nat}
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
    (op : B.hasOneOriginalGuardTriple P)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) := by
  have sp t : 0<(1:R)/T t := inverse_positive_of_positive _ (ht t)
  obtain ⟨i,j,d,ij,iz,jz,tr,ind⟩ := op
  obtain ⟨k,ki,kj⟩ := another_of_three hq i j ij
  let e := Fin.cast hb.symm (omitFamilyIndex (Fin.cast hb d) (0:Fin 1))
  have de : d≠e := fun eq=>omitFamilyIndex_not (Fin.cast hb d) 0
    (Fin.ext (congrArg (fun u : Fin B.b=>u.val) eq.symm))
  obtain ⟨q⟩ := B.rank_three_one_guard_triple_terminal P i j k ij (Ne.symm ki) (Ne.symm kj)
    d e de (original_guard_positive_square B e) iz jz tr ind hk sp y yL
  have p := q.energy C full reg ho X hX T B.fm B.fi (by omega) φ φ0 φ1
  simpa only [Nat.add_comm 2 f] using (show ∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
    4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t)) from
    ⟨q.σ,q.ss,p⟩)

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
