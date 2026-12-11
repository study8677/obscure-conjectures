import AWGNDoubleDivergentOpposedGuard
import AWGNTwoPairsTwoRegularCone

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

private theorem weighted_two_regular_single_support {d : Nat}
    (V : Fin 2→Fin d→R) (c : Fin 2→R) (i j : Fin 2) (ne : i≠j) (cz : c j=0) :
    ∀ k,coordinates V c k=c i*V i k := by
  intro k
  have E : (fun k'=>c k'*V k' k)=(fun k'=>if k'=i then c i*V i k else 0) := by
    funext a
    by_cases ai : a=i
    · subst a;simp only [ite_true]
    · have aj : a=j := by
        have I := i.isLt
        have J := j.isLt
        have A := a.isLt
        have X : a.val≠i.val := fun h=>ai (Fin.ext h)
        have Y : i.val≠j.val := fun h=>ne (Fin.ext h)
        exact Fin.ext (by omega)
      subst a
      simp only [ite_eq_right (Ne.symm ne),cz,AwgnFieldToolkit.zero_mul]
  unfold coordinates
  rw [E,AwgnFieldProjection.finSum_single]

set_option maxHeartbeats 14500000 in
theorem two_pairs_two_regular_two_divergent_covering_edges {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 2→Fin 2→CentroidBlock m) (D : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (dg : ∀ i,good (D i)) (fg : ∀ i,good (F i))
    (ai : ∀ i,Function.Injective (A i)) (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (dj : Function.Injective D) (da : ∀ i j k,D i≠A j k) (df : ∀ i j,D i≠F j)
    (fd : ∀ i j k,F i≠A j k) (fi : Function.Injective F)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ∀ i,ω (D i)=0)
    (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S v id)
    (cA : Fin 2→R) (cAp : ∀ i,0<cA i) (oppA : ∀ i j,v (A i 1) j= -(cA i*v (A i 0) j))
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j) (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (z : ∀ i,(pk i).weight=0)
    (aP : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dP : ∀ i,0<dot (v (D i)) (v (D i)))
    (ab : ∀ i j,i≠j→dot (v (A i 0)) (v (A j 0))=0)
    (ad : ∀ i j,dot (v (A i 0)) (v (D j))=0)
    (di : CoordinateIndependent (fun i=>v (D i)))
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (y : Fin f→Fin (n+4)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ i j : Fin 2,i≠j ∧ ∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ α β : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ t i,0<β t i) ∧ (∀ t,finSum (β t)=1) ∧
      HasTargetDotEdges (f+2) (fun t=>Fin.cases
        (coordinates (fun a=>Z (σ t) (appendReservedOwner (A 0) (D i) a)) (α t))
        (Fin.cases (coordinates (fun a=>Z (σ t) (appendReservedOwner (A 1) (D j) a)) (β t)) (fun i=>Z (σ t) (F i)))) := by
  intro inv wl vl
  have ei : CoordinateIndependent (fun i=>v (A i 0)) :=
    AwgnFieldProjection.orthogonal_independent _ (fun i z=>by have H:=aP i;grind only) ab
  obtain ⟨c,c0,cE,_,_,_,_,_,both⟩ := two_pairs_two_regular_compact_cone W W0 WL Z o good A ag dis F fg fi fd
    s K H Q S G fr ω v az l lp lz D dg dz da df id (fun t=>Nat.lt_succ_self t) pk y yL ei di ad dP off wl vl
  obtain ⟨i,j,ij,ci,ei',ej,cj,de,fy⟩ := both z
  have Aanti k : (pk 0).val k= -(c 0 i*v (D i) k) := by
    have E := congrFun (cE 0) k
    change (pk 0).val k= -(coordinates (fun i=>v (D i)) (c 0) k) at E
    rwa [weighted_two_regular_single_support (fun i=>v (D i)) (c 0) i j ij cj k] at E
  have Banti k : (pk 1).val k= -(c 1 j*v (D j) k) := by
    have E := congrFun (cE 1) k
    change (pk 1).val k= -(coordinates (fun i=>v (D i)) (c 1) k) at E
    rwa [weighted_two_regular_single_support (fun i=>v (D i)) (c 1) j i (Ne.symm ij) ei' k] at E
  have f0 i j : RealConverges (fun t=>Z t (F i) j) 0 := by simpa only [fy] using yL i j
  refine ⟨i,j,ij,?_⟩
  exact double_divergent_pair_regular_target_edges W W0 WL Z o good s K H Q S G K0 sp fr
    (A 0) (A 1) (D i) (D j) F (ag 0) (ag 1) (dg i) (dg j) fg (ai 0) (ai 1) (dis 1 0 (by decide))
    (da i 0) (da i 1) (da j 0) (da j 1) (fun h=>ij (dj h)) (fun i j=>fd i 0 j) (fun i j=>fd i 1 j)
    (fun k=>Ne.symm (df i k)) (fun k=>Ne.symm (df j k)) f0 v ω (az 0) (az 1) (dz i) (dz j) (pk 0) (pk 1)
    (cA 0) (cA 1) (cAp 0) (cAp 1) (oppA 0) (oppA 1) (l 0) (l 1) (lp 0) (lp 1) (lz 0) (lz 1)
    (z 0) (z 1) (c 0 i) (c 1 j) ci ej Aanti Banti (aP 0) (aP 1) (dP i) (dP j)
    (ab 0 1 (by decide)) de (ad 0 i) (ad 0 j) (ad 1 i) (ad 1 j) wl vl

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
