import AWGNFourteenthFiveTailInitialRoutes
import AWGNFourteenthPureTriangleTwoRetainedTerminal
import AWGNFourteenthThreeRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

private theorem find_two_unused_in_five {q : Nat} (hq : q=5) (I : Fin 3→Fin q) :
    ∃ l r,l≠r ∧ (∀ a,l≠I a) ∧ (∀ a,r≠I a) := by
  subst q
  have c : ∀ i j k : Fin 5,∃ l r,l≠r ∧ l≠i ∧ l≠j ∧ l≠k ∧ r≠i ∧ r≠j ∧ r≠k := by decide
  obtain ⟨l,r,lr,li,lj,lk,ri,rj,rk⟩ := c (I 0) (I 1) (I 2)
  refine ⟨l,r,lr,?_,?_⟩
  · intro a
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · exact li
    · exact lj
    · exact lk
  · intro a
    rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
    · exact ri
    · exact rj
    · exact rk

private theorem find_three_unused_in_five {q : Nat} (hq : q=5) (i j : Fin q) :
    ∃ k l r,k≠l ∧ k≠r ∧ l≠r ∧
      (∀ a,threeRetainedOwners k l r a≠i) ∧ (∀ a,threeRetainedOwners k l r a≠j) := by
  subst q
  have c : ∀ i j : Fin 5,∃ k l r,k≠l ∧ k≠r ∧ l≠r ∧
      k≠i ∧ l≠i ∧ r≠i ∧ k≠j ∧ l≠j ∧ r≠j := by decide
  obtain ⟨k,l,r,kl,kr,lr,ki,li,ri,kj,lj,rj⟩ := c i j
  refine ⟨k,l,r,kl,kr,lr,?_,?_⟩
  · exact Fin.cases ki (Fin.cases li (fun _=>ri))
  · exact Fin.cases kj (Fin.cases lj (fun _=>rj))

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_five_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=5) (hb : B.b=0) (hh : h=10)
    (one : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (second : ∀ (i j : Fin B.q) (_ij : i≠j) (u : R),
      (P.cov i).pk.weight=0 → (P.cov j).pk.weight=0 → 0<u →
      (∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0) →
      ∀ (J : Fin 3→Fin B.q), Function.Injective J → (∀ a,J a≠i) → (∀ a,J a≠j) →
      ∀ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,
      ∀ σ : Nat→Nat,AwgnBisection.StrictSteps σ →
        ∀ X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
          (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ,
        let d := (Fin.cases X.val (fun k=>(P.cov (J k)).pk.val) : Fin 4→Fin (n+7)→R)
        let e := (Fin.cases X.weight (fun k=>(P.cov (J k)).pk.weight) : Fin 4→R)
        ∀ l r : Fin 4,l≠r → e l=0 → e r=0 → ∀ t : R,0<t → (∀ a,d l a+t*d r a=0) →
          (∀ a,a≠l→a≠r→dot (d l) (d a)=0 ∧ dot (d r) (d a)=0) →
          (∀ a,dot (d l) (y a)=0 ∧ dot (d r) (y a)=0) →
          Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f))) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  have hc := B.height_count
  have ha : B.a=5 := by omega
  let V : Fin (B.q+(B.b+f))→Fin (n+7)→R :=
    Fin.addCases (fun i=>(P.cov i).pk.val) (Fin.addCases (fun i=>v (B.D i)) y)
  let g : Fin (B.q+(B.b+f))→R :=
    Fin.addCases (fun i=>(P.cov i).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
  rcases B.five_tail_initial_routes ha P sp y yl with direct|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,_,_,_⟩
  · exact Or.inl (by simpa only [show B.q+(B.b+f)-2=3+f by omega] using direct)
  have onlyMacro u : ∃ i : Fin B.q,I u=Fin.castAdd (B.b+f) i := by
    have split (x : Fin (B.q+(B.b+f))) : g x=0→∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i :=
      Fin.addCases (motive:=fun x=>g x=0→∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i)
        (fun i _=>⟨i,rfl⟩) (fun z=>Fin.addCases
          (motive:=fun z=>g (Fin.natAdd B.q z)=0→∃ i : Fin B.q,Fin.natAdd B.q z=Fin.castAdd (B.b+f) i)
          (fun d _=>Fin.elim0 (Fin.cast hb d))
          (fun i z=>by
            have x : (1:R)=0 := by simpa only [g,Fin.addCases_right] using z
            grind only) z) x
    exact split (I u) (Iz u)
  let p u := Classical.choose (onlyMacro u)
  have pe u : I u=Fin.castAdd (B.b+f) (p u) := Classical.choose_spec (onlyMacro u)
  have pi : Function.Injective p := fun a b e=>Ii ((pe a).trans ((congrArg (Fin.castAdd (B.b+f)) e).trans (pe b).symm))
  have pv u : V (I u)=(P.cov (p u)).pk.val := by simp only [pe,V,Fin.addCases_left]
  have pz u : (P.cov (p u)).pk.weight=0 := by simpa only [pe,g,Fin.addCases_left] using Iz u
  have bal : coordinates (fun u=>(P.cov (p u)).pk.val) c=(fun _=>0) := (funext pv) ▸ cz
  rcases (show a=1 ∨ a=2 from by omega) with eq|eq <;> subst a
  · let i := p 0
    let j := p 1
    have ij : i≠j := fun e=>(by decide : (0:Fin 2)≠1) (pi e)
    obtain ⟨k,l,r,kl,kr,lr,hi,hj⟩ := find_three_unused_in_five hq i j
    let J := threeRetainedOwners k l r
    let pick := threeRetainedTailPick B.k k l r
    have Ji := threeRetainedOwners_injective kl kr lr
    have ti := B.three_retained_tail_pick_independent k l r kl kr lr
    obtain ⟨u,up,opp⟩ := positive_two_support_opposed_ratio (fun t=>(P.cov (p t)).pk.val) c cp bal
    rcases B.rank_five_opposed_covers_line i j ij J Ji hi hj pick ti P y yl K0 sp
      (by simp only [one]) (pz 0) (pz 1) u up opp with direct|⟨H,σ,ss,X,a,b,ab,az,bz,t,tp,rel,ext,fy⟩
    · exact Or.inr (Or.inl (by simpa only [show 4+f-1=3+f by omega] using direct))
    · exact Or.inr (Or.inr (second i j ij u (pz 0) (pz 1) up opp J Ji hi hj H σ ss X a b ab az bz t tp rel ext fy))
  · obtain ⟨l,r,lr,li,ri⟩ := find_two_unused_in_five hq p
    exact Or.inr (Or.inr (B.pure_triangle_two_retained_terminal P p pi pz c cp bal l r lr li ri
      (by simp only [one]) K0 sp y yl))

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
