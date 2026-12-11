import AWGNPhysicalThreePairsOneGuardActivate
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)

set_option maxHeartbeats 17000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_pairs_one_guard_family_inputs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (g : Fin B.b) (pp : ∀ i,B.k i=1)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (pz : ∀ i,(P.cov i).pk.weight=0) :
    let good := fun D=>D∈base
    let Input := fun k A=>PhysicalFlatCenteredInput P.W P.W0 Z P.o good s K P.H P.Q P.S P.G P.frame
      v (threePairsOneGuardRank k) A
    let head : Fin 4→Fin (n+7)→R :=
      Fin.addCases (motive:=fun _=>Fin (n+7)→R) (fun j : Fin 3=>(P.cov (Fin.cast hq.symm j)).pk.val)
        (fun _ : Fin 1=>v (B.D g))
    ∃ C : ∀ k : Fin 4,Fin (threePairsOneGuardRank k+1)→CentroidBlock m,
      ∃ X : ∀ k,Input k (C k),
      (∀ k j,good (C k j)) ∧ (∀ k,Function.Injective (C k)) ∧
      (∀ k l,k≠l→∀ u v,C k u≠C l v) ∧
      (∀ i k j,B.F i≠C k j) ∧ (∀ l,l≠g→∀ k j,B.D l≠C k j) ∧ (∀ k,(X k).prepare.head=head k) ∧
      (∀ (i : Fin B.q) (j : Fin (B.k i+1)),
        ∃ t : Fin 4,∃ u : Fin (threePairsOneGuardRank t+1),C t u=B.A i j) := by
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
  let left (k : Fin 4) (e : k.val<3) : Fin B.q := ⟨k.val,by omega⟩
  let rL (k : Fin 4) (e : k.val<3) : B.k (left k e)=threePairsOneGuardRank k := by
    simp only [pp,threePairsOneGuardRank,e,ite_true]
  let rR (k : Fin 4) (e : ¬k.val<3) : 0=threePairsOneGuardRank k := by
    simp only [threePairsOneGuardRank,e,ite_false]
  let lc (k : Fin 4) (e : k.val<3) (u : Fin (threePairsOneGuardRank k+1)) :=
    B.A (left k e) (Fin.cast (congrArg (fun x=>x+1) (rL k e).symm) u)
  let rc (k : Fin 4) (_ : Fin (threePairsOneGuardRank k+1)) := B.D g
  let LI k (e : k.val<3) : Input k (lc k e) :=
    (PhysicalFlatCenteredInput.covering (pk (left k e)) (r (left k e)) (pz (left k e))
      (B.am (left k e)) (B.ai (left k e)) K0).castRank (rL k e)
  let RI k (e : ¬k.val<3) : Input k (rc k) :=
    (PhysicalFlatCenteredInput.guard (B.D g) (B.dm g)
      ((B.dz g) ▸ P.iw _ (B.dm g))
      (fun j=>P.iv _ (B.dm g) j) (proj g)).castRank (rR k e)
  let pack (k : Fin 4) : Sigma (Input k) :=
    if e : k.val<3 then ⟨lc k e,LI k e⟩ else ⟨rc k,RI k e⟩
  let C k := (pack k).1
  let X k := (pack k).2
  refine ⟨C,X,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k j
    by_cases e : k.val<3
    · simpa only [C,pack,e,dite_true,lc] using B.am (left k e) (Fin.cast (congrArg (fun u=>u+1) (rL k e).symm) j)
    · simpa only [C,pack,e,dite_false,rc] using B.dm g
  · intro k i j eq
    by_cases e : k.val<3
    · have q := B.ai (left k e) (by simpa only [C,pack,e,dite_true,lc] using eq)
      exact Fin.ext (congrArg (fun u : Fin (B.k (left k e)+1)=>u.val) q)
    · apply Fin.ext
      have a := i.isLt
      have b := j.isLt
      simp only [threePairsOneGuardRank,e,ite_false] at a b
      omega
  · intro k l ne i j eq
    by_cases ek : k.val<3 <;> by_cases el : l.val<3
    · have n : left k ek≠left l el := fun h=>ne (Fin.ext (congrArg (fun u : Fin B.q=>u.val) h))
      exact B.dis (left k ek) (left l el) n _ _ (by simpa only [C,pack,ek,el,dite_true,lc] using eq)
    · exact B.da g (left k ek) _ (by simpa only [C,pack,ek,el,dite_true,dite_false,lc,rc] using eq.symm)
    · exact B.da g (left l el) _ (by simpa only [C,pack,ek,el,dite_true,dite_false,lc,rc] using eq)
    · have eq' : k=l := Fin.ext (by have a:=k.isLt;have b:=l.isLt;omega)
      exact (ne eq').elim
  · intro i k j eq
    by_cases e : k.val<3
    · exact B.fa i (left k e) _ (by simpa only [C,pack,e,dite_true,lc] using eq)
    · exact B.df g i (by simpa only [C,pack,e,dite_false,rc] using eq.symm)
  · intro l ne k j eq
    by_cases e : k.val<3
    · exact B.da l (left k e) _ (by simpa only [C,pack,e,dite_true,lc] using eq)
    · exact ne (B.di (by simpa only [C,pack,e,dite_false,rc] using eq))
  · intro k
    refine Fin.addCases (m:=3) (n:=1) (motive:=fun k=>((pack k).2).prepare.head=head k) ?_ ?_ k
    · intro j
      let k : Fin 4 := Fin.castAdd 1 j
      have e : k.val<3 := j.isLt
      have m : left k e=Fin.cast hq.symm j := Fin.ext rfl
      change ((pack k).2).prepare.head=head (Fin.castAdd 1 j)
      have packL : pack k=⟨lc k e,LI k e⟩ := dite_eq_left e
      rw [packL]
      change (LI k e).prepare.head=head (Fin.castAdd 1 j)
      rw [show head (Fin.castAdd 1 j)=(P.cov (Fin.cast hq.symm j)).pk.val from Fin.addCases_left j]
      unfold LI
      rw [PhysicalFlatCenteredInput.castRank_head]
      change (P.cov (left k e)).pk.val=(P.cov (Fin.cast hq.symm j)).pk.val
      rw [m]
    · intro j
      let k : Fin 4 := Fin.natAdd 3 j
      have e : ¬k.val<3 := by change ¬3+j.val<3;omega
      change ((pack k).2).prepare.head=head (Fin.natAdd 3 j)
      have packR : pack k=⟨rc k,RI k e⟩ := dite_eq_right e
      rw [packR]
      change (RI k e).prepare.head=head (Fin.natAdd 3 j)
      rw [show head (Fin.natAdd 3 j)=v (B.D g) from Fin.addCases_right j]
      unfold RI
      rw [PhysicalFlatCenteredInput.castRank_head]
      rfl
  · intro i j
    let t : Fin 4 := Fin.castAdd 1 (Fin.cast hq i)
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
