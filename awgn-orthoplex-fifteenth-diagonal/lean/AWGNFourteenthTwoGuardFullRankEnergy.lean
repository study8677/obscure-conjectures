import AWGNFullTailTwoGuardAllSupportsSeven
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNDependentFamilyEnergyFive
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem simplex_label_eq_after_cast {m q : Nat} {a : Fin q→Nat}
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) {i j : Fin q} (eq : i=j)
    (u : Fin (a j+1)) :
    A i (Fin.cast (congrArg (fun z=>a z+1) eq.symm) u)=A j u := by
  subst j
  rfl

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_guard_full_rank_energy {m n f h : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (ht : ∀ t,0<T t) (K : R) (hk : 0≤K)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) (centroidBlocks C) ω v h)
    (hh : h=B.q+7) (hb : B.b=2)
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((B.q+f:Nat):R))*(((B.q+f:Nat):R))-((B.q+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) := by
  classical
  let Z := centroidCodeScaled X T
  let s := fun t=>(1:R)/T t
  have sp t : 0<s t := inverse_positive_of_positive _ (ht t)
  let q := B.q-1
  have hq : B.q=q+1 := by have H:=B.multi;dsimp [q];omega
  let ix := Fin.cast hq.symm
  let dx := Fin.cast hb.symm
  have ixI : Function.Injective ix := fun i j e=>Fin.ext (congrArg (fun u : Fin B.q=>u.val) e)
  have dxI : Function.Injective dx := fun i j e=>Fin.ext (congrArg (fun u : Fin B.b=>u.val) e)
  let a := fun i=>B.k (ix i)
  let A := fun i=>B.A (ix i)
  let D := fun i=>B.D (dx i)
  let l := fun i=>B.l (ix i)
  let pk := fun i=>(P.cov (ix i)).pk
  have ha : B.a=5 := by have E:=B.height_count;omega
  let old := fun i : Fin 5=>B.pick (Fin.cast ha.symm i)
  have eq i : ix (Fin.cast hq (old i).1)=(old i).1 := Fin.ext rfl
  let pick : Fin 5→Sigma (fun i : Fin (q+1)=>Fin (a i+1)) :=
    fun i=>⟨Fin.cast hq (old i).1, Fin.cast (congrArg (fun z=>B.k z+1) (eq i).symm) (old i).2⟩
  have ep i : A (pick i).1 (pick i).2=B.A (old i).1 (old i).2 := simplex_label_eq_after_cast B.A (eq i) (old i).2
  have ei : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)) := by
    rw [show (fun i=>v (A (pick i).1 (pick i).2))=(fun i=>v (B.A (old i).1 (old i).2)) from funext (fun i=>congrArg v (ep i))]
    exact independent_rows_cast ha.symm _ B.ei
  have dI : CoordinateIndependent (fun i=>v (D i)) := independent_rows_cast hb.symm _ B.dd
  have aa i j (e : i≠j) u w : A i u≠A j w := B.dis _ _ (fun h=>e (ixI h)) _ _
  have ready i (wz : (pk i).weight=0) : Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o
      (fun D=>D∈centroidBlocks C) (A i) s K P.H P.Q P.S P.G P.frame v (pk i)) :=
    (P.cov (ix i)).centered P.WL P.frame (B.am _) wz (B.lp _) (B.lm _) (B.lz _) (fun u=>P.iv _ (B.am _ u))
  have dp (i : Fin 2) : 0<dot (v (D i)) (v (D i)) := by
    have base := AwgnFieldProjection.dot_self_nonneg (v (D i))
    apply Classical.byContradiction
    intro neg
    have z : dot (v (D i)) (v (D i))=0 := by grind only
    let c : Fin 2→R := fun j=>if j=i then 1 else 0
    have zc j : finSum (fun k=>c k*v (D k) j)=0 := by
      have E : (fun k=>c k*v (D k) j)=(fun k=>if k=i then v (D i) j else 0) := by
        funext k
        by_cases e : k=i
        · subst k; simp only [c,ite_true,Lean.Grind.Semiring.one_mul]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      rw [E,AwgnFieldProjection.finSum_single]
      exact AwgnFieldProjection.dot_self_eq_zero _ z j
    have bad := dI c zc i
    simp only [c,ite_true] at bad
    grind only
  obtain ⟨result⟩ := full_tail_two_guard_all_supports_seven a P.W P.W0 P.WL Z P.o
    (fun D=>D∈centroidBlocks C) s K P.H P.Q P.S P.G hk sp P.frame A (fun i=>B.am (ix i))
    B.F B.fm B.fi aa (fun i j=>B.fa i (ix j)) ω v (fun i=>B.az (ix i)) l (fun i=>B.lp (ix i)) (fun i=>B.lz (ix i))
    pick ei D (fun i j e=>dxI (B.di e)) (fun i=>B.dm (dx i)) (fun i=>B.dz (dx i)) dI dp
    (fun i j ne=>B.doff _ _ (fun h=>ne (dxI h))) (fun i j=>B.da (dx i) (ix j)) (fun i=>B.df (dx i))
    (fun i j r=>B.ed (ix i) j (dx r)) pk (fun i=>B.ai (ix i)) (fun i=>B.tail_independent (ix i)) ready y yL P.iw P.iv
  exact ⟨result.σ,result.ss,by
    rw [hq]
    exact result.energy C full reg ho X hX T B.fm B.fi (by omega) φ φ0 φ1⟩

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
