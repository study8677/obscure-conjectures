import AWGNFourteenthFourTailPureSecondaryNoTwoGuardsOutside
import AWGNFourteenthRankFourPurePairAllGuardsPlane
import AWGNFourteenthTwoRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_secondary_mixed_guard_labels {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (ha : B.a=4) (hb : B.b=2)
    (i j : Fin B.q) (I : Fin 2→Fin B.q) (hi : ∀ a,I a≠i) (hj : ∀ a,I a≠j)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (jz : (P.cov j).pk.weight=0) (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (J : Fin 2→Fin (3+(B.b+f))) (Ji : Function.Injective J)
    (c : Fin 2→R) (cp : ∀ a,0<c a) :
    let C : Fin 3→Fin (n+7)→R := Fin.cases X.val (fun a=>(P.cov (I a)).pk.val)
    let w₀ : Fin 3→R := Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight)
    let V : Fin (3+(B.b+f))→Fin (n+7)→R := Fin.addCases C (Fin.addCases (fun d=>v (B.D d)) y)
    let w : Fin (3+(B.b+f))→R := Fin.addCases w₀ (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ a,w (J a)=0) → coordinates (fun a=>V (J a)) c=(fun _=>0) →
    (∀ j,(∀ a,J a≠j)→∀ a,dot (V (J a)) (V j)=0) →
    ∃ a : Fin 3,∃ d : Fin B.b,
      (J 0=Fin.castAdd (B.b+f) a ∧ J 1=Fin.natAdd 3 (Fin.castAdd f d)) ∨
      (J 1=Fin.castAdd (B.b+f) a ∧ J 0=Fin.natAdd 3 (Fin.castAdd f d)) := by
  intro C w₀ V w wz cz ext
  let A (a : Fin 3) := Fin.castAdd (B.b+f) a
  let G (d : Fin B.b) := Fin.natAdd 3 (Fin.castAdd f d)
  have av a : V (A a)=C a := by simp only [A,V,Fin.addCases_left]
  have aw a : w (A a)=w₀ a := by simp only [A,w,Fin.addCases_left]
  have gv d : V (G d)=v (B.D d) := by simp only [G,V,Fin.addCases_right,Fin.addCases_left]
  have diff a d : A a≠G d := by
    intro e
    have vq := congrArg (fun t : Fin (3+(B.b+f))=>t.val) e
    change a.val=3+d.val at vq
    have lt := a.isLt
    omega
  have split x : w x=0→(∃ a,x=A a)∨(∃ d,x=G d) := by
    refine Fin.addCases (motive:=fun x=>w x=0→(∃ a,x=A a)∨(∃ d,x=G d)) ?_ ?_ x
    · exact fun a _=>Or.inl ⟨a,rfl⟩
    · intro b
      refine Fin.addCases (motive:=fun b=>w (Fin.natAdd 3 b)=0→(∃ a,Fin.natAdd 3 b=A a)∨(∃ d,Fin.natAdd 3 b=G d)) ?_ ?_ b
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro a h
        have e : (1:R)=0 := by simpa only [w,Fin.addCases_right] using h
        grind only
  have notSame : J 0≠J 1 := fun eq=>(by decide : (0:Fin 2)≠1) (Ji eq)
  rcases split _ (wz 0) with ⟨a,ae⟩|⟨d,de⟩ <;> rcases split _ (wz 1) with ⟨b,be⟩|⟨e,ee⟩
  · exfalso
    have an : a≠b := fun e=>notSame (ae.trans ((congrArg A e).trans be.symm))
    have pick : ∃ s : Fin 2,∃ k : Fin 2,J s=A k.succ := by
      by_cases az : a=0
      · have bn : b≠0 := fun e=>an (az.trans e.symm)
        exact Fin.cases (motive:=fun b=>b≠0→J 1=A b→∃ s : Fin 2,∃ k : Fin 2,J s=A k.succ)
          (fun h=>(h rfl).elim) (fun b _ e=>⟨1,b,e⟩) b bn be
      · exact Fin.cases (motive:=fun a=>a≠0→J 0=A a→∃ s : Fin 2,∃ k : Fin 2,J s=A k.succ)
          (fun h=>(h rfl).elim) (fun a _ e=>⟨0,a,e⟩) a az ae
    obtain ⟨s,k,se⟩ := pick
    have z := wz s
    rw [se,aw] at z
    have kg d : dot (P.cov (I k)).pk.val (v (B.D d))=0 := by
      have no t : J t≠G d := by
        rcases (by decide : ∀ t : Fin 2,t=0∨t=1) t with rfl|rfl
        · rw [ae]; exact diff a d
        · rw [be]; exact diff b d
      simpa only [se,av,gv,C,Fin.cases_succ] using ext (G d) no s
    exact B.four_tail_two_orthogonal_covers_no_two_exterior_guards ha hb P y yl j (I k) jz z
      (H.pOther 0 (I k) (hi k) (hj k)) qg kg
  · exact ⟨a,e,Or.inl ⟨ae,ee⟩⟩
  · exact ⟨b,d,Or.inr ⟨be,de⟩⟩
  · exfalso
    have ne : d≠e := fun h=>notSame (de.trans ((congrArg G h).trans ee.symm))
    let K := twoRetainedOwners d e
    have ki := independent_injective_owner_subframe (fun a=>v (B.D a)) B.dd K (twoRetainedOwners_injective ne)
    have vr : (fun a=>V (J a))=(fun a=>v (B.D (K a))) := by
      funext a
      rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with rfl|rfl
      · rw [de,gv];rfl
      · rw [ee,gv];rfl
    rw [vr] at cz
    have z := ki c (congrFun cz) 0
    have p := cp 0
    grind only

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
