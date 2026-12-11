import AWGNSimplexFamilyNegativeRayDichotomyFiveSixResidual
import AWGNSimplexCoveringPairAdapterFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 8500000 in
theorem two_pairs_triangle_regular_ray_fiveSixResidual {m n f : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 3→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (B : Fin 3→CentroidBlock m) (bg : ∀ i,good (B i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v) (ab : ∀ i j u,A i j≠B u)
    (fa : ∀ i j u,F i≠A j u) (fb : ∀ i j,F i≠B j)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0) (bz : ∀ i,ω (B i)=0)
    (aL : Fin 3→Fin 2→R) (aLp : ∀ i j,0<aL i j)
    (aLz : ∀ i,coordinates (fun j=>v (A i j)) (aL i)=(fun _=>0))
    (bL : Fin 3→R) (bLp : ∀ i,0<bL i)
    (bLz : coordinates (fun j=>v (B j)) bL=(fun _=>0))
    (EI : CoordinateIndependent (joinVectors (fun i : Fin 2=>v (B i.succ)) (fun i : Fin 3=>v (A i 0))))
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (db : ∀ i,D≠B i) (df : ∀ i,D≠F i)
    (dva : ∀ i,dot (v (A i 0)) (v D)=0) (dvb : ∀ i : Fin 2,dot (v (B i.succ)) (v D)=0)
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,PairCoveringCompactOnFiveSixResidual W W0 Z o good (A i) s K S v τ)
    (c : Fin 3→R) (op : ∀ i j,v (A i 1) j= -(c i*v (A i 0) j))
    (pb : SimplexCompactCovering W W0 Z o good B s K S v τ)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let U := fun t=>Fin.cases (coordinates (fun j=>Z (τ t) (B j)) (pb.α t))
      (fun i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t))
    (HasTargetDotEdges (4+f) (fun t=>Fin.addCases (U t) (fun i=>Z (τ t) (F i)))) ∨
    ((∀ i j,y i j=0) ∧
      ((pb.weight=0 ∧ ∃ r:R,0<r ∧ (∀ j,pb.val j= -(r*v D j)) ∧
          ∀ i,0<(pk i).weight ∧ (∀ j,(pk i).val j=0)) ∨
       (∃ i,(pk i).weight=0 ∧ ∃ r:R,0<r ∧ (∀ j,(pk i).val j= -(r*v D j)) ∧
          (0<pb.weight ∧ (∀ j,pb.val j=0)) ∧
          (∀ k,k≠i→0<(pk k).weight ∧ (∀ j,(pk k).val j=0))))) := by
  intro inv wl vl U
  let sz : Fin 4→Nat := Fin.cases 3 (fun _=>2)
  let Aall : (i : Fin 4)→Fin (sz i)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (sz i)→CentroidBlock m) B A
  let l : (i : Fin 4)→Fin (sz i)→R := Fin.cases (motive:=fun i=>Fin (sz i)→R) bL aL
  let P : ∀ i,SimplexCompactCovering W W0 Z o good (Aall i) s K S v τ :=
    Fin.cases (motive:=fun i=>SimplexCompactCovering W W0 Z o good (Aall i) s K S v τ)
      pb (fun i=>simplex_covering_from_opposite_pair_fiveSixResidual (pk i) (c i) (op i))
  have gp i : ∀ j,good (Aall i j) :=
    Fin.cases (motive:=fun i=>∀ j,good (Aall i j)) bg ag i
  have zp i : ∀ j,ω (Aall i j)=0 :=
    Fin.cases (motive:=fun i=>∀ j,ω (Aall i j)=0) bz az i
  have lp i : ∀ j,0<l i j := Fin.cases (motive:=fun i=>∀ j,0<l i j) bLp aLp i
  have lz i : coordinates (fun j=>v (Aall i j)) (l i)=(fun _=>0) :=
    Fin.cases (motive:=fun i=>coordinates (fun j=>v (Aall i j)) (l i)=(fun _=>0)) bLz aLz i
  have dis i j (ne : i≠j) : ∀ u v,Aall i u≠Aall j v := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u v,Aall i u≠Aall j v) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u v,Aall 0 u≠Aall j v)
        (fun h=>False.elim (h rfl)) (fun j _ u v=>Ne.symm (ab j v u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u v,Aall i.succ u≠Aall j v)
        (fun _ u v=>ab i u v) (fun j h=>aa i j (fun e=>h (congrArg Fin.succ e))) j
  have fd i j : ∀ u,F i≠Aall j u :=
    Fin.cases (motive:=fun j=>∀ u,F i≠Aall j u) (fb i) (fa i) j
  have ds j : ∀ u,D≠Aall j u :=
    Fin.cases (motive:=fun j=>∀ u,D≠Aall j u) db da j
  let Lp : Fin 2→Sigma (fun i : Fin 4=>Fin (sz i)) := fun i=>⟨0,i.succ⟩
  let Rp : Fin 3→Sigma (fun i : Fin 4=>Fin (sz i)) := fun i=>⟨i.succ,(show Fin (sz i.succ) from (0:Fin 2))⟩
  let pick : Fin 5→Sigma (fun i : Fin 4=>Fin (sz i)) :=
    Fin.addCases (m:=2) (n:=3) (motive:=fun _=>Sigma (fun i : Fin 4=>Fin (sz i))) Lp Rp
  have VE i : v (Aall (pick i).1 (pick i).2)=
      joinVectors (fun i : Fin 2=>v (B i.succ)) (fun i : Fin 3=>v (A i 0)) i := by
    refine Fin.addCases (m:=2) (n:=3) (motive:=fun i=>v (Aall (pick i).1 (pick i).2)=
      joinVectors (fun i : Fin 2=>v (B i.succ)) (fun i : Fin 3=>v (A i 0)) i) ?_ ?_ i
    · intro i
      have J : pick (Fin.castAdd 3 i)=Lp i := Fin.addCases_left i
      have T := congrArg (fun z : Sigma (fun i : Fin 4=>Fin (sz i))=>v (Aall z.1 z.2)) J
      rw [joinVectors,Fin.addCases_left]
      exact T
    · intro i
      have J : pick (Fin.natAdd 2 i)=Rp i := Fin.addCases_right i
      have T := congrArg (fun z : Sigma (fun i : Fin 4=>Fin (sz i))=>v (Aall z.1 z.2)) J
      rw [joinVectors,Fin.addCases_right]
      exact T
  have VI : CoordinateIndependent (fun i=>v (Aall (pick i).1 (pick i).2)) := by
    rw [funext VE];exact EI
  have Dv i : dot (v (Aall (pick i).1 (pick i).2)) (v D)=0 := by
    rw [VE]
    refine Fin.addCases (m:=2) (n:=3) ?_ ?_ i
    · intro j;simpa only [joinVectors,Fin.addCases_left] using dvb j
    · intro j;simpa only [joinVectors,Fin.addCases_right] using dva j
  rcases simplex_family_negative_ray_dichotomy_fiveSixResidual sz W W0 WL Z o good Aall gp dis F fg fi fd s K H Q S G fr
    ω v zp l lp lz pick VI D dg dz dp ds df Dv τ ts P y yL wl vl with done|⟨j,w,r,rp,ve,other,y0⟩
  · left
    have E t i : coordinates (fun a=>Z (τ t) (Aall i a)) ((P i).α t)=U t i := by
      refine Fin.cases (motive:=fun i=>coordinates (fun a=>Z (τ t) (Aall i a)) ((P i).α t)=U t i) rfl (fun i=>rfl) i
    simpa only [E] using done
  · right
    refine ⟨y0,?_⟩
    revert w ve other
    refine Fin.cases (motive:=fun j=>(P j).weight=0→(∀ u,(P j).val u= -(r*v D u))→(∀ i,i≠j→0<(P i).weight ∧ (∀ u,(P i).val u=0))
      → ((pb.weight=0 ∧ ∃ r:R,0<r ∧ (∀ j,pb.val j= -(r*v D j)) ∧
          ∀ i,0<(pk i).weight ∧ (∀ j,(pk i).val j=0)) ∨
       (∃ i,(pk i).weight=0 ∧ ∃ r:R,0<r ∧ (∀ j,(pk i).val j= -(r*v D j)) ∧
          (0<pb.weight ∧ (∀ j,pb.val j=0)) ∧
          (∀ k,k≠i→0<(pk k).weight ∧ (∀ j,(pk k).val j=0))))) ?_ ?_ j
    · intro w ve other
      exact Or.inl ⟨w,r,rp,ve,fun i=>other i.succ (by intro h;have q := congrArg Fin.val h;change i.val+1=0 at q;omega)⟩
    · intro i w ve other
      refine Or.inr ⟨i,w,r,rp,ve,other 0 (fun h=>by have h:=congrArg Fin.val h;change 0=i.val+1 at h;omega),?_⟩
      intro k ne
      exact other k.succ (fun h=>ne (Fin.succ_inj.mp h))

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
