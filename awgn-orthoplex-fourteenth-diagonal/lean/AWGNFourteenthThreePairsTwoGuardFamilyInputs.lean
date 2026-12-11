import AWGNPhysicalThreePairsTwoGuardsTerminal
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)

set_option maxHeartbeats 17000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_two_guard_family_inputs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (pz : ∀ i,(P.cov i).pk.weight=0) :
    let good := fun D=>D∈base
    let Input := fun k A=>PhysicalFlatCenteredInput P.W P.W0 Z P.o good s K P.H P.Q P.S P.G P.frame
      v (threePairsTwoGuardRank k) A
    let head : Fin 5→Fin (n+7)→R :=
      Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun j : Fin 3=>(P.cov (Fin.cast hq.symm j)).pk.val)
        (fun j : Fin 2=>v (B.D (Fin.cast hb.symm j)))
    ∃ C : ∀ k : Fin 5,Fin (threePairsTwoGuardRank k+1)→CentroidBlock m,
      ∃ X : ∀ k,Input k (C k),
      (∀ k j,good (C k j)) ∧ (∀ k,Function.Injective (C k)) ∧
      (∀ k l,k≠l→∀ u v,C k u≠C l v) ∧
      (∀ i k j,B.F i≠C k j) ∧ (∀ k,(X k).prepare.head=head k) ∧
      (∀ (i : Fin B.q) (j : Fin (B.k i+1)),
        ∃ t : Fin 5,∃ u : Fin (threePairsTwoGuardRank t+1),C t u=B.A i j) := by
  intro good Input head
  classical
  let pk i := (P.cov i).pk
  have ready i : Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (B.A i) s K
      P.H P.Q P.S P.G P.frame v (pk i)) :=
    (P.cov i).centered P.WL P.frame (B.am i) (pz i) (B.lp i) (B.lm i) (B.lz i)
      (fun a=>P.iv _ (B.am i a))
  let r i := Classical.choice (ready i)
  let i₀ : Fin B.q := Fin.cast hq.symm (0:Fin 3)
  have proj (j : Fin B.b) := (physical_union_normalized_limits P.W P.W0 P.WL Z P.o good s K
    P.H P.Q P.S P.G P.frame (pk i₀).p id (fun _ _ h=>h) (fun i=>⟨(pk i₀).p i,rfl⟩)
    (pk i₀).h P.frame.2.2.2.2.2.2.2.1 (fun t=>coordinates (fun i=>Z t (B.A i₀ i)) ((pk i₀).α t))
    (r i₀).w (pk i₀).val (pk i₀).Wval (r i₀).ownMacroL).2
      (B.D j) (B.dm j) (v (B.D j)) (fun k=>P.iv _ (B.dm j) k)
  let left (k : Fin 5) (e : k.val<3) : Fin B.q := ⟨k.val,by omega⟩
  let right (k : Fin 5) (e : ¬k.val<3) : Fin B.b := ⟨k.val-3,by have h:=k.isLt;omega⟩
  let rL (k : Fin 5) (e : k.val<3) : B.k (left k e)=threePairsTwoGuardRank k := by
    simp only [pp,threePairsTwoGuardRank,e,ite_true]
  let rR (k : Fin 5) (e : ¬k.val<3) : 0=threePairsTwoGuardRank k := by
    simp only [threePairsTwoGuardRank,e,ite_false]
  let lc (k : Fin 5) (e : k.val<3) (u : Fin (threePairsTwoGuardRank k+1)) :=
    B.A (left k e) (Fin.cast (congrArg (fun x=>x+1) (rL k e).symm) u)
  let rc (k : Fin 5) (e : ¬k.val<3) (_ : Fin (threePairsTwoGuardRank k+1)) := B.D (right k e)
  let LI k (e : k.val<3) : Input k (lc k e) :=
    (PhysicalFlatCenteredInput.covering (pk (left k e)) (r (left k e)) (pz (left k e))
      (B.am (left k e)) (B.ai (left k e)) K0).castRank (rL k e)
  let RI k (e : ¬k.val<3) : Input k (rc k e) :=
    (PhysicalFlatCenteredInput.guard (B.D (right k e)) (B.dm (right k e))
      ((B.dz (right k e)) ▸ P.iw _ (B.dm (right k e)))
      (fun j=>P.iv _ (B.dm (right k e)) j) (proj (right k e))).castRank (rR k e)
  let pack (k : Fin 5) : Sigma (Input k) :=
    if e : k.val<3 then ⟨lc k e,LI k e⟩ else ⟨rc k e,RI k e⟩
  let C k := (pack k).1
  let X k := (pack k).2
  refine ⟨C,X,?_,?_,?_,?_,?_,?_⟩
  · intro k j
    by_cases e : k.val<3
    · simpa only [C,pack,e,dite_true,lc] using B.am (left k e) (Fin.cast (congrArg (fun u=>u+1) (rL k e).symm) j)
    · simpa only [C,pack,e,dite_false,rc] using B.dm (right k e)
  · intro k i j eq
    by_cases e : k.val<3
    · have q := B.ai (left k e) (by simpa only [C,pack,e,dite_true,lc] using eq)
      exact Fin.ext (congrArg (fun u : Fin (B.k (left k e)+1)=>u.val) q)
    · apply Fin.ext
      have a := i.isLt
      have b := j.isLt
      simp only [threePairsTwoGuardRank,e,ite_false] at a b
      omega
  · intro k l ne i j eq
    by_cases ek : k.val<3 <;> by_cases el : l.val<3
    · have n : left k ek≠left l el := fun h=>ne (Fin.ext (congrArg (fun u : Fin B.q=>u.val) h))
      exact B.dis (left k ek) (left l el) n _ _ (by simpa only [C,pack,ek,el,dite_true,lc] using eq)
    · exact B.da (right l el) (left k ek) _ (by simpa only [C,pack,ek,el,dite_true,dite_false,lc,rc] using eq.symm)
    · exact B.da (right k ek) (left l el) _ (by simpa only [C,pack,ek,el,dite_true,dite_false,lc,rc] using eq)
    · have n : right k ek≠right l el := by
        intro h
        have e := congrArg (fun u : Fin B.b=>u.val) h
        change k.val-3=l.val-3 at e
        exact ne (Fin.ext (by omega))
      exact n (B.di (by simpa only [C,pack,ek,el,dite_false,rc] using eq))
  · intro i k j eq
    by_cases e : k.val<3
    · exact B.fa i (left k e) _ (by simpa only [C,pack,e,dite_true,lc] using eq)
    · exact B.df (right k e) i (by simpa only [C,pack,e,dite_false,rc] using eq.symm)
  · intro k
    refine Fin.addCases (m:=3) (n:=2) (motive:=fun k=>((pack k).2).prepare.head=head k) ?_ ?_ k
    · intro j
      let k : Fin 5 := Fin.castAdd 2 j
      have e : k.val<3 := j.isLt
      have m : left k e=Fin.cast hq.symm j := Fin.ext rfl
      change ((pack k).2).prepare.head=head (Fin.castAdd 2 j)
      have packL : pack k=⟨lc k e,LI k e⟩ := dite_eq_left e
      rw [packL]
      change (LI k e).prepare.head=head (Fin.castAdd 2 j)
      rw [show head (Fin.castAdd 2 j)=(P.cov (Fin.cast hq.symm j)).pk.val from Fin.addCases_left j]
      unfold LI
      rw [PhysicalFlatCenteredInput.castRank_head]
      change (P.cov (left k e)).pk.val=(P.cov (Fin.cast hq.symm j)).pk.val
      rw [m]
    · intro j
      let k : Fin 5 := Fin.natAdd 3 j
      have e : ¬k.val<3 := by change ¬3+j.val<3;omega
      have m : right k e=Fin.cast hb.symm j := Fin.ext (by change 3+j.val-3=j.val;omega)
      change ((pack k).2).prepare.head=head (Fin.natAdd 3 j)
      have packR : pack k=⟨rc k e,RI k e⟩ := dite_eq_right e
      rw [packR]
      change (RI k e).prepare.head=head (Fin.natAdd 3 j)
      rw [show head (Fin.natAdd 3 j)=v (B.D (Fin.cast hb.symm j)) from Fin.addCases_right j]
      unfold RI
      rw [PhysicalFlatCenteredInput.castRank_head]
      change v (B.D (right k e))=v (B.D (Fin.cast hb.symm j))
      rw [m]
  · intro i j
    let t : Fin 5 := Fin.castAdd 2 (Fin.cast hq i)
    have e : t.val<3 := (Fin.cast hq i).isLt
    let u := Fin.cast (congrArg (fun x=>x+1) (rL t e)) (Fin.cast (by rw [show left t e=i from Fin.ext rfl]) j)
    refine ⟨t,u,?_⟩
    simp only [C,pack,e,dite_true,lc,u,Fin.cast_cast]
    have same (a b : Fin B.q) (h : a=b) (j : Fin (B.k a+1)) :
        B.A b (Fin.cast (congrArg (fun u=>B.k u+1) h) j)=B.A a j := by
      subst b
      rfl
    exact same i (left t e) (Fin.ext rfl) j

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
