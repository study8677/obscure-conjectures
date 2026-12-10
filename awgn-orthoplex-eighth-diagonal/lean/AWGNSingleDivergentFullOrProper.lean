import AWGNOneDivergentFullSupportTargetEdges
import AWGNTwoPairsTwoRegularCone
import AWGNSingleDivergentRegularSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

private theorem weighted_two_regular_single_support_release {d : Nat}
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

set_option maxHeartbeats 22000000 in
theorem two_pairs_two_regular_single_divergent_full_or_proper {m n f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 2→Fin 2→CentroidBlock m) (D : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (dg : ∀ i,good (D i)) (fg : ∀ i,good (F i))
    (ai : Function.Injective (A 0)) (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (dj : Function.Injective D) (da : ∀ i j k,D i≠A j k) (df : ∀ i j,D i≠F j)
    (fd : ∀ i j k,F i≠A j k) (fi : Function.Injective F)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ∀ i,ω (D i)=0)
    (pk : ∀ i,PairCoveringCompactOnFour W W0 Z o good (A i) s K S v id)
    (cA : Fin 2→R) (cAp : ∀ i,0<cA i) (oppA : ∀ i j,v (A i 1) j= -(cA i*v (A i 0) j))
    (l : Fin 2→Fin 2→R) (lp : ∀ i j,0<l i j) (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (z0 : (pk 0).weight=0) (z1 : 0<(pk 1).weight)
    (aP : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dP : ∀ i,0<dot (v (D i)) (v (D i)))
    (ab : ∀ i j,i≠j→dot (v (A i 0)) (v (A j 0))=0)
    (ad : ∀ i j,dot (v (A i 0)) (v (D j))=0)
    (di : CoordinateIndependent (fun i=>v (D i)))
    (off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (y : Fin f→Fin (n+4)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    (∃ σ : Nat→Nat, StrictSteps σ ∧ ∃ α : Nat→Fin 4→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      HasTargetDotEdges (f+2) (fun t=>Fin.cases
        (coordinates (fun a=>Z (σ t) (pairRegularSites (A 0) D a)) (α t))
        (Fin.cases (coordinates (fun i=>Z (σ t) (A 1 i)) ((pk 1).α (σ t))) (fun i=>Z (σ t) (F i))))) ∨
    ∃ i j : Fin 2,i≠j ∧ dot (v (D i)) (v (D j))=0 ∧
      (∃ r:R,0<r ∧ ∀ k,(pk 0).val k= -(r*v (D i) k)) ∧
      (∃ r:R,0≤r ∧ (pk 1).val=(fun k=> -(r*v (D j) k))) ∧
      (∀ u,∃ r:R,0≤r ∧ y u=(fun k=> -(r*v (D j) k))) := by
  classical
  intro inv wl vl
  have ei : CoordinateIndependent (fun i=>v (A i 0)) :=
    AwgnFieldProjection.orthogonal_independent _ (fun i z=>by have H:=aP i;grind only) ab
  obtain ⟨c,c0,cE,sep,cp0,_,_,kill,_⟩ := two_pairs_two_regular_compact_cone W W0 WL Z o good A ag dis F fg fi fd
    s K H Q S G fr ω v az l lp lz D dg dz da df id (fun t=>Nat.lt_succ_self t) pk y yL ei di ad dP off wl vl
  obtain ⟨zW,zE,polD,DR,_⟩ :=
    two_pairs_two_regular_compact_polar_geometry W W0 WL Z o good A ag dis F fg fi fd s K H Q S G fr ω v az l lp lz
      D dg dz da df id (fun t=>Nat.lt_succ_self t) pk y yL wl vl
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have EW i j : dot (W0 i) (v (A j 0))=0 := geom.2.1 _ (ag j 0) _ (fun t=>inv t (A j 0))
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (vl _ (ag j 0)) i
  let Head : Fin (n+2)→Fin (n+4)→R := joinVectors W0 (fun i=>v (A i 0))
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 ei EW
  have DN i j : dot (Head i) (v (D j))=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (v (D j))=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using DR j i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right] using ad i j) i
  let b : Fin (2+f)→Fin (n+4)→R := Fin.addCases (fun a=>(pk a).val) y
  have bN j i : dot (Head i) (b j)=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (b j)=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left,b] using zW j i)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right,b] using zE j i) i
  have support : ∃ i,0<c 0 i := by
    by_cases H : ∃ i,0<c 0 i
    · exact H
    · have zero : c 0=(fun _=>0) := funext (fun i=>by have n:=c0 0 i;have bad : ¬0<c 0 i := fun h=>H ⟨i,h⟩;grind only)
      have Q := cp0 0 z0
      have E := cE 0
      rw [zero] at E
      have e : (pk 0).val=(fun _=>0) := by
        funext j
        have H := congrFun E j
        simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at H
        grind only
      rw [e,AwgnFieldProjection.dot_zero_right] at Q
      grind only
  have Bn i : dot (Head i) (pk 1).val=0 := by
    simpa only [b,Fin.addCases_left] using bN (Fin.castAdd f 1) i
  have Fn k i : dot (Head i) (y k)=0 := by
    simpa only [b,Fin.addCases_right] using bN (Fin.natAdd 2 k) i
  have Bpol i : dot (v (D i)) (pk 1).val≤0 := by
    simpa only [Fin.addCases_left] using polD i (Fin.castAdd f 1)
  have Fpol i j : dot (v (D i)) (y j)≤0 := by
    simpa only [Fin.addCases_right] using polD i (Fin.natAdd 2 j)
  have Bkill i (ip : 0<c 0 i) : dot (v (D i)) (pk 1).val=0 := (kill 0 i z0 ip).1 1 (by decide)
  have Fkill i j (ip : 0<c 0 i) : dot (v (D i)) (y j)=0 := (kill 0 i z0 ip).2 j
  rcases polar_two_regular_full_or_orthogonal_single_support Head HI (fun i=>v (D i)) di DN off dP
      (c 0) (c0 0) support (sep 0) with ⟨all,zero⟩|⟨i,j,ij,ip,jz,de,ray⟩
  · left
    have B0 := zero _ Bn Bkill
    have Fz i := zero _ (Fn i) (fun j=>Fkill j i)
    let B := simplex_covering_from_opposite_pair (pk 1) (cA 1) (oppA 1)
    have inj : Function.Injective (pairRegularSites (A 0) D) := by
      intro i j
      refine Fin.addCases (motive:=fun i=>pairRegularSites (A 0) D i=pairRegularSites (A 0) D j→i=j) ?_ ?_ i
      · intro i
        refine Fin.addCases (motive:=fun j=>pairRegularSites (A 0) D (pairRegularA i)=pairRegularSites (A 0) D j→pairRegularA i=j) ?_ ?_ j
        · intro j E
          change pairRegularSites (A 0) D (pairRegularA i)=pairRegularSites (A 0) D (pairRegularA j) at E
          rw [pairRegular_A,pairRegular_A] at E
          exact congrArg pairRegularA (ai E)
        · intro j E
          change pairRegularSites (A 0) D (pairRegularA i)=pairRegularSites (A 0) D (pairRegularB j) at E
          rw [pairRegular_A,pairRegular_B] at E
          exact False.elim (da j 0 i E.symm)
      · intro i
        refine Fin.addCases (motive:=fun j=>pairRegularSites (A 0) D (pairRegularB i)=pairRegularSites (A 0) D j→pairRegularB i=j) ?_ ?_ j
        · intro j E
          change pairRegularSites (A 0) D (pairRegularB i)=pairRegularSites (A 0) D (pairRegularA j) at E
          rw [pairRegular_B,pairRegular_A] at E
          exact False.elim (da i 0 j E)
        · intro j E
          change pairRegularSites (A 0) D (pairRegularB i)=pairRegularSites (A 0) D (pairRegularB j) at E
          rw [pairRegular_B,pairRegular_B] at E
          exact congrArg pairRegularB (dj E)
    exact one_divergent_full_support_target_edges W W0 WL Z o good s K H Q S G K0 sp sL fr (A 0) (A 1) D F
      (ag 0) (ag 1) dg fg inj (dis 1 0 (by decide)) (fun i j=>Ne.symm (da j 1 i)) (fun i j=>fd i 0 j)
      (fun i j=>fd i 1 j) (fun i j=>Ne.symm (df j i)) (fun i j=>da i 0 j)
      (fun i j=>by simpa only [Fz] using yL i j) v ω (az 1) dz (pk 0) B
      (cA 0) (cAp 0) (oppA 0) (l 1) (lp 1) (lz 1) z0 z1 B0 (c 0) all (cE 0)
      (aP 0) (aP 1) di (ab 0 1 (by decide)) (ad 0) (ad 1) wl vl
  · right
    refine ⟨i,j,ij,de,⟨c 0 i,ip,?_⟩,ray _ Bn Bpol (Bkill i ip),fun a=>ray _ (Fn a) (fun k=>Fpol k a) (Fkill i a ip)⟩
    intro k
    have H := congrFun (cE 0) k
    change (pk 0).val k= -(coordinates (fun i=>v (D i)) (c 0) k) at H
    rwa [weighted_two_regular_single_support_release (fun i=>v (D i)) (c 0) i j ij jz k] at H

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
