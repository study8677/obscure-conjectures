import AWGNThreeSimplexesUniqueFirstGuardActualSix
import AWGNThreeSimplexesTwoGuardProperFirstSix
import AWGNThreeGuardComplementRay
import AWGNDependentFamilyThreeGuardFullPolarRoutesSix
import AWGNFullTailAnyGuardFullSupportSix
import AWGNSimplexFamilyCompactPolarGeometryFiveSixResidual
import AWGNBoundedAnyFamilyFullPolarCone
import AWGNFullPolarDisjointActiveSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem three_simplexes_three_guards_after_full_support_six {m n f : Nat} (a : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin 3)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j a,F i≠A j a)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin 3)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 3→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (da : ∀ i j a,D i≠A j a) (df : ∀ i j,D i≠F j)
    (pick : Fin 3→Sigma (fun i : Fin 3=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2))) (DI : CoordinateIndependent (fun i=>v (D i)))
    (ED : ∀ i a j,dot (v (A i a)) (v (D j))=0)
    (Dn : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ai : ∀ i,Function.Injective (A i)) (di : Function.Injective D)
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)))
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good
      (A i) s K H Q S G fr v (pk i)))
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t i=>coordinates (fun j=>Z t (A i j)) ((pk i).α t)
    Nonempty (ThreeGroupTargetWitness good Z F) ∨
    (HasTargetDotEdges (3+f) (fun t=>Fin.addCases (U t) (fun i=>Z t (F i))) ∨
    (∃ (i : Fin 3) (b : Nat) (guards : Fin (b+1)→Fin 3), let ix := omitFamilyIndex i
      ∃ σ,StrictSteps σ ∧ ∃ θ : Nat→Fin ((a i+1)+(b+1))→R,(∀ t j,0≤θ t j) ∧ (∀ t,finSum (θ t)=1) ∧
        HasTargetDotEdges ((2+f)+1) (fun t=>Fin.cases
          (coordinates (fun j=>Z (σ t) (Fin.addCases (A i) (fun k=>D (guards k)) j)) (θ t))
          (Fin.addCases (fun j=>coordinates (fun k=>Z (σ t) (A (ix j) k)) ((pk (ix j)).α (σ t))) (fun i=>Z (σ t) (F i)))))) := by
  classical
  intro inv iw iv U
  have out := dependent_family_three_guard_full_polar_routes_six a W W0 WL Z o good A ag aa F fg fi fa s K H Q S G fr ω v az l lp lz
    D dg dz da df pick EI DI (fun i j=>ED (pick i).1 (pick i).2 j) Dn pk y yL iw iv
  rcases out with term|⟨b,b0,be,_,i,wz,c,c0,ce,act,part,pm,pf,_⟩
  · exact Or.inr (Or.inl term)
  · by_cases full : ∀ a,0<c a
    · let x : Fin (3+f)→Fin (n+6)→R := Fin.addCases (fun i=>(pk i).val) y
      let g : Fin (3+f)→R := Fin.addCases (fun i=>(pk i).weight) (fun _ : Fin f=>(1:R))
      let b' : Fin (3+f)→Fin 3→R := fun j=>if j=Fin.castAdd f i then c else b j
      have bx j : x j=(fun l=> -(coordinates (fun a=>v (D a)) (b' j) l)) := by
        by_cases e : j=Fin.castAdd f i
        · subst j;simpa only [x,b',ite_true,Fin.addCases_left] using ce
        · simpa only [x,b',e,ite_false] using be j
      have px j (ne : j≠Fin.castAdd f i) a : dot (v (D a)) (x j)=0 := by
        revert ne
        refine Fin.addCases (motive:=fun j=>j≠Fin.castAdd f i→dot (v (D a)) (x j)=0) ?_ ?_ j
        · intro k ne
          have neq : i≠k := fun e=>ne (by rw [e])
          simpa only [x,Fin.addCases_left] using pm a (full a) k neq
        · intro k _
          simpa only [x,Fin.addCases_right] using pf a (full a) k
      have pz j (ne : j≠Fin.castAdd f i) : x j=(fun _=>0) :=
        vanishes_if_spanning_polar_orthogonal (fun i=>v (D i)) (b' j) (x j) (bx j) (px j ne)
      have gp j (ne : j≠Fin.castAdd f i) : 0<g j := by
        revert ne
        refine Fin.addCases (motive:=fun j=>j≠Fin.castAdd f i→0<g j) ?_ ?_ j
        · intro k ne
          simp only [g,Fin.addCases_left]
          have nm : (pk k).weight≠0 := by
            intro z
            obtain ⟨l,hl⟩ := physical_covering_val_nonzero_of_weight_zero (pk k) z
            apply hl
            simpa only [x,Fin.addCases_left] using congrFun (pz _ ne) l
          have w := (pk k).weight0
          grind only
        · intro k _
          simp only [g,Fin.addCases_right]
          grind only
      have bw : ∀ a,0<b' (Fin.castAdd f i) a := by simpa only [b',ite_true] using full
      obtain ⟨σ,ss,θ,θp,θm,ed⟩ := full_tail_any_guard_full_support_targets_six (e:=3) (b:=3) (q:=2) (by decide)
        a W W0 WL Z o good s K H Q S G K0 sp fr A ag F fg aa fa ω v az l lp lz pick EI
        D di dg dz DI da df ED pk ai ta ready y yL iw iv b' bx i wz bw gp px
      exact Or.inr (Or.inr ⟨i,2,id,σ,ss,θ,θp,θm,ed⟩)
    · have eq : ∃ a,c a=0 := by
        apply Classical.byContradiction
        intro h
        exact full (fun a=>by have u:=c0 a;have k:c a≠0:=fun z=>h ⟨a,z⟩;grind only)
      by_cases two : ∃ u v : Fin 3,u≠v ∧ 0<c u ∧ 0<c v
      · obtain ⟨u,w,uw,up,wp⟩ := two
        obtain ⟨e,ez⟩ := eq
        have outcome := three_simplexes_two_guard_proper_first_six a W W0 WL Z o good A ag aa F fg fi fa s K H Q S G K0 sp fr ω v az l lp lz
            D dg dz da df pick EI DI ED pk ai di ta ready i wz u w e uw c c0 up wp ez ce part b b0 pm y yL pf be iw iv
        rcases outcome with p|⟨τ,ts,θ,θp,θm,ed⟩|⟨first,j,p,hp,loc,po,co,σ,ss,m,r,m0,r0,mc,mL,rL,terminal,glob,defL⟩
        · exact Or.inl p
        · let guard : Fin 3→Fin 3 := Fin.addCases (m:=2) (n:=1) (twoGuardFace u w) (fun _=>e)
          refine Or.inr (Or.inr ⟨i,2,guard,τ,ts,θ,θp,θm,?_⟩)
          exact ed
        · exact Or.inr (Or.inr ⟨i,1,twoGuardFace u w,(fun t=>first.σ (σ t)),strict_steps_compose_sequences first.σ σ first.ss ss,
              (fun t=>first.θ (σ t)),(fun t j=>le_of_lt (first.tp (σ t) j)),(fun t=>first.tm (σ t)),terminal⟩)
      · have unique u v (hu : 0<c u) (hv : 0<c v) : u=v := by
          apply Classical.byContradiction
          intro ne
          exact two ⟨u,v,ne,hu,hv⟩
        obtain ⟨e,ep⟩ := act
        have zer j (h : j≠e) : c j=0 := by
          apply Classical.byContradiction
          intro ne
          have p : 0<c j := by have q:=c0 j;grind only
          exact h (unique j e p ep)
        have one : (pk i).val=(fun j=> -(c e*v (D e) j)) := by
          rw [ce,three_guard_singleton_coordinates (fun j=>v (D j)) c e zer]
        have next := three_simplexes_unique_first_guard_actual_six a W W0 WL Z o good A ag aa F fg fi fa s K H Q S G K0 sp fr ω v az l lp lz
          D dg dz da df pick EI DI ED Dn pk ai di ta ready i wz e (c e) ep one
          (fun j ne=>part j e (zer j ne) ep) (fun j ne=>pm e ep j (Ne.symm ne)) y yL (pf e ep) iw iv
        exact Or.inl next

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
