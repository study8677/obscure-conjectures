import AWGNSimplexFamilyCompactLineFive
import AWGNCompactRankOneFamilyRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

noncomputable def SimplexLineRaw {m n q f : Nat} {arity : Fin q→Nat}
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (τ : Nat→Nat)
    (A : (i : Fin q)→Fin (arity i)→CentroidBlock m)
    (F : Fin f→CentroidBlock m) (α : (i : Fin q)→Nat→Fin (arity i)→R) :
    Nat→Fin (q+f)→Fin (n+5)→R :=
  fun t=>Fin.addCases (fun i=>coordinates (fun j=>Z (τ t) (A i j)) (α i t)) (fun i=>Z (τ t) (F i))

noncomputable def SimplexLineWeight {q f : Nat} (w : Fin q→R) : Fin (q+f)→R :=
  Fin.addCases w (fun _ : Fin f=>1)

set_option maxHeartbeats 8500000 in
theorem simplex_family_compact_line_routes_five {m n f q : Nat}
    (arity : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+5)→R) (W0 : Fin n→Fin (n+5)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+5)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (A : (i : Fin q)→Fin (arity i)→CentroidBlock m)
    (ag : ∀ i j,good (A i j)) (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k) (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin q)→Fin (arity i)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (pick : Fin 4→Sigma (fun i : Fin q=>Fin (arity i)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (τ : Nat→Nat) (ts : StrictSteps τ)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v τ)
    (y : Fin f→Fin (n+5)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let Raw := SimplexLineRaw Z τ A F (fun i=>(pk i).α)
    let _Wgt : Fin (q+f)→R := SimplexLineWeight (fun i=>(pk i).weight)
    (∀ i j,i≠j→∀ t,dot (Raw t i) (Raw t j)≤K) ∧
    ( (∃ (s : R) (u : Fin (q+f)→R),0≤s ∧
        ∀ i j,i≠j→RealConverges (fun t=>dot (Raw t i) (Raw t j)) (s*u i*u j)) ∨
      (∃ b,∀ i j,i≠b→j≠b→i≠j→∃ h:R,0≤h ∧ RealConverges (fun t=>dot (Raw t i) (Raw t j)) h) ∨
      (∃ (a b : Fin q) (x : Fin (n+5)→R) (c : Fin (q+f)→R),a≠b ∧ 0<dot x x ∧
        (∀ i,dot (W0 i) x=0) ∧ (∀ i,dot (v (A (pick i).1 (pick i).2)) x=0) ∧
        (pk a).weight=0 ∧ (pk b).weight=0 ∧ c (Fin.castAdd f a)*c (Fin.castAdd f b)<0 ∧
        (∀ i j,(pk i).val j=c (Fin.castAdd f i)*x j) ∧
        (∀ i j,y i j=0) ∧
        (∀ i,i≠a→i≠b→0<(pk i).weight ∧ ∀ j,(pk i).val j=0))) := by
  intro inv iL vL Raw Wgt
  let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((pk i).α t)
  let P := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pk i).p j)) ((pk i).h t) (U t i)
  let Proj : Nat→Fin (q+f)→Fin (n+5)→R := fun t=>Fin.addCases (P t) (fun i=>Z (τ t) (F i))
  let scale : Nat→Fin (q+f)→R := fun t=>Fin.addCases
    (fun i=>compactSiteWeight (fun _ : Fin 1=>P t i) 0) (fun _ : Fin f=>1)
  obtain ⟨x,c,xp,span,eq,nz,rel⟩ :=
    simplex_family_on_common_compact_line_five arity W W0 WL Z o good A ag dis F fg fi fd s K H Q S G fr
      ω v az l lp lz pick EI τ ts pk y yL iL vL
  have rel' i j (ne : i≠j) :
      RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Proj t i) (Proj t j)) K := rel i j ne
  have wp t i : 0<scale t i := Fin.addCases (motive:=fun i=>0<scale t i)
    (fun a=>by simpa only [scale,Fin.addCases_left] using compact_weight_positive (fun _ : Fin 1=>P t a) 0)
    (fun _=>by simp only [scale,Fin.addCases_right];grind only) i
  have W0g i : 0≤Wgt i := Fin.addCases (motive:=fun i=>0≤Wgt i)
    (fun a=>by simpa only [Wgt,SimplexLineWeight,Fin.addCases_left] using (pk a).weight0)
    (fun _=>by simp only [Wgt,SimplexLineWeight,Fin.addCases_right];grind only) i
  have WgL i : RealConverges (fun t=>scale t i) (Wgt i) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>scale t i) (Wgt i))
      (fun a=>by simpa only [scale,Wgt,SimplexLineWeight,Fin.addCases_left] using (pk a).weightL)
      (fun _=>by simpa only [scale,Wgt,SimplexLineWeight,Fin.addCases_right] using limit_const (1:R)) i
  have pL i j : RealConverges (fun t=>scale t i*Proj t i j) (c i*x j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>scale t i*Proj t i j) (c i*x j)) ?_ ?_ i
    · intro a
      have V := eq (Fin.castAdd f a) j
      simp only [Fin.addCases_left] at V
      rw [←V]
      simpa only [scale,Proj,Fin.addCases_left] using (pk a).valL j
    · intro a
      have V := eq (Fin.natAdd q a) j
      simp only [Fin.addCases_right] at V
      rw [←V]
      simpa only [scale,Proj,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using
        limit_along_strict_steps _ _ (yL a j) τ ts
  refine ⟨fun i j ne=>(rel' i j ne).1,?_⟩
  rcases compact_rank_one_family_routes Raw Proj K scale Wgt c x xp wp W0g nz WgL pL rel' with
    all | one | ⟨i,j,ij,iz,jz,opp,other⟩
  · exact Or.inl ⟨dot x x,fun i=>c i/Wgt i,AwgnFieldToolkit.le_of_lt xp,all.2⟩
  · obtain ⟨b,_,_,L⟩ := one
    exact Or.inr (Or.inl ⟨b,L⟩)
  · have pickHeavy (i : Fin (q+f)) : Wgt i=0→∃ j,i=Fin.castAdd f j := by
      refine Fin.addCases (motive:=fun i=>Wgt i=0→∃ j,i=Fin.castAdd f j)
        (fun a _=>⟨a,rfl⟩) ?_ i
      intro a h
      have E : (1:R)=0 := by simpa only [Wgt,SimplexLineWeight,Fin.addCases_right] using h
      grind only
    obtain ⟨a,ha⟩ := pickHeavy i iz
    obtain ⟨b,hb⟩ := pickHeavy j jz
    subst i
    subst j
    have hw := span ⟨Fin.castAdd f a,nz _ iz⟩
    refine Or.inr (Or.inr ⟨a,b,x,c,fun e=>ij (congrArg (Fin.castAdd f) e),xp,hw.1,hw.2,?_,?_,opp,?_,?_,?_⟩)
    · simpa only [Wgt,SimplexLineWeight,Fin.addCases_left] using iz
    · simpa only [Wgt,SimplexLineWeight,Fin.addCases_left] using jz
    · intro i j
      simpa only [Fin.addCases_left] using eq (Fin.castAdd f i) j
    · intro i j
      have h := eq (Fin.natAdd q i) j
      have lo : (Fin.natAdd q i).val=q+i.val := rfl
      have h1 : Fin.natAdd q i≠Fin.castAdd f a := fun e=>by
        have W := congrArg Fin.val e
        simp only [lo,Fin.val_castAdd] at W
        omega
      have h2 : Fin.natAdd q i≠Fin.castAdd f b := fun e=>by
        have W := congrArg Fin.val e
        simp only [lo,Fin.val_castAdd] at W
        omega
      simpa only [Fin.addCases_right,(other _ h1 h2).2,AwgnFieldToolkit.zero_mul] using h
    · intro i ia ib
      have L := other (Fin.castAdd f i) (fun e=>ia (Fin.ext (congrArg (fun u : Fin (q+f)=>u.val) e)))
        (fun e=>ib (Fin.ext (congrArg (fun u : Fin (q+f)=>u.val) e)))
      refine ⟨?_,?_⟩
      · simpa only [Wgt,SimplexLineWeight,Fin.addCases_left] using L.1
      · intro j
        simpa only [Fin.addCases_left,L.2,AwgnFieldToolkit.zero_mul] using eq (Fin.castAdd f i) j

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
