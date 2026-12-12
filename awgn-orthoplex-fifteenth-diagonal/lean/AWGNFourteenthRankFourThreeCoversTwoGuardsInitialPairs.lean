import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankFourThreeCoversTwoGuardsUntilPairs

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_three_covers_two_guards_initial_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let _V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let _g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    (∃ i j : Fin B.q,i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ u : R,0<u ∧ (∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0) ∧
        ∀ d : Fin B.b,dot (P.cov j).pk.val (v (B.D d))=0) ∨
    (∃ i : Fin B.q,∃ d : Fin B.b,(P.cov i).pk.weight=0 ∧ ∃ u : R,0<u ∧
      (∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) ∧
        (∀ e : Fin B.b,e≠d→dot (P.cov i).pk.val (v (B.D e))=0 ∧ dot (v (B.D d)) (v (B.D e))=0)) := by
  intro V g
  rcases B.rank_four_three_covers_two_guards_until_pairs hq hb ha count P K0 sp y yl with
    direct|win|win|win|⟨i,j,ij,iz,jz,u,up,opp,ex⟩
  · exact Or.inl direct
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  have split x : g x=0→(∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d)) := by
    refine Fin.addCases (motive:=fun x=>g x=0→(∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ x
    · exact fun i _=>Or.inl ⟨i,rfl⟩
    · intro a
      refine Fin.addCases (motive:=fun a=>g (Fin.natAdd B.q a)=0→
        (∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨
        (∃ d : Fin B.b,Fin.natAdd B.q a=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ a
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro b eq
        have bad : (1:R)=0 := by simpa only [g,Fin.addCases_right] using eq
        grind only
  rcases split i iz with ⟨a,ae⟩|⟨a,ae⟩ <;> rcases split j jz with ⟨b,be⟩|⟨b,be⟩ <;> subst i <;> subst j
  · have ne : a≠b := fun e=>ij (congrArg (Fin.castAdd (B.b+f)) e)
    apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inr;apply Or.inl
    refine ⟨a,b,ne,?_,?_,u,up,?_,?_⟩
    · simpa only [g,Fin.addCases_left] using iz
    · simpa only [g,Fin.addCases_left] using jz
    · simpa only [V,Fin.addCases_left] using opp
    · intro d
      have no (k : Fin B.q) : Fin.natAdd B.q (Fin.castAdd f d)≠Fin.castAdd (B.b+f) k := by
        intro eq
        have hh := congrArg Fin.val eq
        change B.q+d.val=k.val at hh
        have lt:=k.isLt
        omega
      simpa only [V,Fin.addCases_left,Fin.addCases_right] using (ex _ (no a) (no b)).2
  · have eq : ∀ a',(P.cov a).pk.val a'+u*v (B.D b) a'=0 := by
      simpa only [V,Fin.addCases_left,Fin.addCases_right] using opp
    have wz : (P.cov a).pk.weight=0 := by simpa only [g,Fin.addCases_left] using iz
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a,b,wz,u,up,eq,?_⟩))))
    intro e eb
    have mi : Fin.natAdd B.q (Fin.castAdd f e)≠Fin.castAdd (B.b+f) a := by
      intro h
      have he := congrArg (fun t : Fin (B.q+(B.b+f))=>t.val) h
      change B.q+e.val=a.val at he
      have lt:=a.isLt
      omega
    have mj : Fin.natAdd B.q (Fin.castAdd f e)≠Fin.natAdd B.q (Fin.castAdd f b) := by
      intro h
      apply eb
      have he := congrArg (fun t : Fin (B.q+(B.b+f))=>t.val) h
      change B.q+e.val=B.q+b.val at he
      exact Fin.ext (by omega)
    exact ⟨by simpa only [V,Fin.addCases_left,Fin.addCases_right] using (ex _ mi mj).1,
      by simpa only [V,Fin.addCases_left,Fin.addCases_right] using (ex _ mi mj).2⟩
  · have eq₀ : ∀ a',v (B.D a) a'+u*(P.cov b).pk.val a'=0 := by
      simpa only [V,Fin.addCases_left,Fin.addCases_right] using opp
    let t := (1:R)/u
    have tp : 0<t := inverse_positive_of_positive _ up
    have un : u≠0 := by grind only
    have tu : t*u=1 := AwgnFieldToolkit.div_mul_cancel un
    have eq a' : (P.cov b).pk.val a'+t*v (B.D a) a'=0 := by
      have mul := congrArg (fun x:R=>t*x) (eq₀ a')
      grind only
    have wz : (P.cov b).pk.weight=0 := by simpa only [g,Fin.addCases_left] using jz
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b,a,wz,t,tp,eq,?_⟩))))
    intro e ea
    have mi : Fin.natAdd B.q (Fin.castAdd f e)≠Fin.natAdd B.q (Fin.castAdd f a) := by
      intro h
      apply ea
      have he := congrArg (fun t : Fin (B.q+(B.b+f))=>t.val) h
      change B.q+e.val=B.q+a.val at he
      exact Fin.ext (by omega)
    have mj : Fin.natAdd B.q (Fin.castAdd f e)≠Fin.castAdd (B.b+f) b := by
      intro h
      have he := congrArg (fun t : Fin (B.q+(B.b+f))=>t.val) h
      change B.q+e.val=b.val at he
      have lt:=b.isLt
      omega
    exact ⟨by simpa only [V,Fin.addCases_left,Fin.addCases_right] using (ex _ mi mj).2,
      by simpa only [V,Fin.addCases_left,Fin.addCases_right] using (ex _ mi mj).1⟩
  · have ne : a≠b := fun p=>ij (congrArg (fun a=>Fin.natAdd B.q (Fin.castAdd f a)) p)
    let J : Fin 2→Fin B.b := Fin.cases a (fun _ : Fin 1=>b)
    have Ji : Function.Injective J := twoRetainedOwners_injective ne
    have di := independent_injective_owner_subframe (fun a=>v (B.D a)) B.dd J Ji
    let c : Fin 2→R := Fin.cases 1 (fun _ : Fin 1=>u)
    have cz : coordinates (fun a=>v (B.D (J a))) c=(fun _=>0) := by
      funext j
      change AwgnFieldProjection.finSum (fun t=>c t*v (B.D (J t)) j)=0
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero]
      change (1:R)*v (B.D a) j+u*v (B.D b) j=0
      simpa only [Lean.Grind.Semiring.one_mul,V,Fin.addCases_left,Fin.addCases_right] using opp j
    have non := di c (congrFun cz) 0
    change (1:R)=0 at non
    grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
