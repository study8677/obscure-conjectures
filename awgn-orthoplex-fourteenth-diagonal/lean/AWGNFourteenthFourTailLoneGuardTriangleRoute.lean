import AWGNFourteenthMixedTriangleTwoRetainedRankFourTerminal
import AWGNFourteenthPureTriangleRankFourOneGuardTerminal
import AWGNFourteenthFourTailRankExact
import AWGNFourteenthRankFourLoneGuardTriangleDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)

private theorem fin3_cases : ∀ l : Fin 3,l=0 ∨ l=1 ∨ l=2 := by decide

private theorem four_tail_choose_two_of_four {q : Nat} (hq : q=4) (i j : Fin q) :
    ∃ l r,l≠r ∧ l≠i ∧ l≠j ∧ r≠i ∧ r≠j := by
  subst q
  exact (by decide : ∀ i j : Fin 4,∃ l r,l≠r ∧ l≠i ∧ l≠j ∧ r≠i ∧ r≠j) i j

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_tail_lone_guard_triangle_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=1) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin (B.q+(B.b+f))) (Ii : Function.Injective I) (c : Fin 3→R) (cp : ∀ i,0<c i)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    (∀ a,g (I a)=0) →
    coordinates (fun i=>V (I i)) c=(fun _=>0) →
    (∀ i,CoordinateIndependent (fun j=>V (I (omitFamilyIndex i j)))) →
    (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) →
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro V g Iz cz bas ext
  classical
  have split (x : Fin (B.q+(B.b+f))) (xz : g x=0) :
      (∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨
      (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d)) := by
    revert xz
    refine Fin.addCases (motive:=fun x=>g x=0→
      (∃ i : Fin B.q,x=Fin.castAdd (B.b+f) i) ∨ (∃ d : Fin B.b,x=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ x
    · exact fun i _=>Or.inl ⟨i,rfl⟩
    · intro a
      refine Fin.addCases (motive:=fun a=>g (Fin.natAdd B.q a)=0→
        (∃ i : Fin B.q,Fin.natAdd B.q a=Fin.castAdd (B.b+f) i) ∨
        (∃ d : Fin B.b,Fin.natAdd B.q a=Fin.natAdd B.q (Fin.castAdd f d))) ?_ ?_ a
      · exact fun d _=>Or.inr ⟨d,rfl⟩
      · intro b eq
        have bad : (1:R)=0 := by simpa only [g,Fin.addCases_right] using eq
        grind only
  have cov_guard (i : Fin B.q) (d : Fin B.b) :
      Fin.castAdd (B.b+f) i≠Fin.natAdd B.q (Fin.castAdd f d) := by
    intro eq
    have e := congrArg Fin.val eq
    change i.val=B.q+d.val at e
    have hh := i.isLt
    omega
  have cov_finite (i : Fin B.q) (a : Fin f) :
      Fin.castAdd (B.b+f) i≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
    intro eq
    have e := congrArg Fin.val eq
    change i.val=B.q+(B.b+a.val) at e
    have hh := i.isLt
    omega
  have guard_finite (d : Fin B.b) (a : Fin f) :
      Fin.natAdd B.q (Fin.castAdd f d)≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
    intro eq
    have e := congrArg Fin.val eq
    change B.q+d.val=B.q+(B.b+a.val) at e
    have hh := d.isLt
    omega
  by_cases has : ∃ l : Fin 3,∃ d : Fin B.b,I l=Fin.natAdd B.q (Fin.castAdd f d)
  · obtain ⟨l,d,lg⟩ := has
    let u := omitFamilyIndex l
    have ui : Function.Injective u := omitFamilyIndex_inj l
    have un a : u a≠l := omitFamilyIndex_not l a
    have isMacro a : ∃ b,I (u a)=Fin.castAdd (B.b+f) b := by
      rcases split (I (u a)) (Iz (u a)) with m|⟨d',eq⟩
      · exact m
      · have eq' : d'=d := Fin.ext (by have n:=d'.isLt;have m:=d.isLt;omega)
        subst d'
        exact (un a (Ii (eq.trans lg.symm))).elim
    obtain ⟨i,ia⟩ := isMacro 0
    obtain ⟨j,ja⟩ := isMacro 1
    have uv : u 0≠u 1 := fun e=>(by decide : (0:Fin 2)≠1) (ui e)
    have ij : i≠j := fun eq=>uv (Ii (ia.trans ((congrArg (Fin.castAdd (B.b+f)) eq).trans ja.symm)))
    let perm : Fin 3→Fin 3 := Fin.cases (u 0) (Fin.cases (u 1) (fun _ : Fin 1=>l))
    have Kval : perm 0=u 0 ∧ perm 1=u 1 ∧ perm 2=l := ⟨rfl,rfl,rfl⟩
    have Ki : Function.Injective perm := by
      intro a b h
      rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl
      all_goals first | rfl | exact (uv h).elim | exact (uv h.symm).elim |
        exact (un 0 h).elim | exact (un 0 h.symm).elim | exact (un 1 h).elim | exact (un 1 h.symm).elim
    obtain ⟨c',c'p,c'z,c'I⟩ := positive_circuit_reindex (fun i=>V (I i)) c cp cz bas perm Ki
    have row0 : V (I (perm 0))=(P.cov i).pk.val := by
      rw [Kval.1,ia]
      simp only [V,Fin.addCases_left]
    have row1 : V (I (perm 1))=(P.cov j).pk.val := by
      rw [Kval.2.1,ja]
      simp only [V,Fin.addCases_left]
    have row2 : V (I (perm 2))=v (B.D d) := by
      rw [Kval.2.2,lg]
      simp only [V,Fin.addCases_right,Fin.addCases_left]
    have tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)) := by
      refine ⟨c' 0,c' 1,c' 2,c'p 0,c'p 1,c'p 2,fun a=>?_⟩
      have h := congrFun c'z a
      change finSum (fun k=>c' k*V (I (perm k)) a)=0 at h
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
      change c' 0*V (I (perm 0)) a+(c' 1*V (I (perm 1)) a+c' 2*V (I (perm 2)) a)=0 at h
      rw [row0,row1,row2] at h
      grind only
    have bases : (fun a : Fin 2=>V (I (perm a.succ)))=
        Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)) := by
      funext a
      refine Fin.cases (motive:=fun a=>V (I (perm a.succ))=Fin.cases
        (motive:=fun _=>Fin (n+7)→R) (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d)) a) row1 ?_ a
      intro a
      have eq : a.succ.succ=(2:Fin 3) := by
        rw [Subsingleton.elim a (0:Fin 1)]
        rfl
      rw [eq,row2]
      rfl
    have ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))) := bases ▸ c'I
    obtain ⟨p,q,pq,pi,pj,qi,qj⟩ := four_tail_choose_two_of_four hq i j
    have rank := (B.four_tail_rank_exact hq count i j p q ij (Ne.symm pi) (Ne.symm qi)
      (Ne.symm pj) (Ne.symm qj) pq).trans ha
    have iz : (P.cov i).pk.weight=0 := by simpa only [ia,g,Fin.addCases_left] using Iz (u 0)
    have jz : (P.cov j).pk.weight=0 := by simpa only [ja,g,Fin.addCases_left] using Iz (u 1)
    have extF a w : I w≠Fin.natAdd B.q (Fin.natAdd B.b a) := by
      rcases split (I w) (Iz w) with ⟨b,eq⟩|⟨d',eq⟩
      · rw [eq];exact cov_finite b a
      · rw [eq];exact guard_finite d' a
    have extM (z : Fin B.q) (zi : z≠i) (zj : z≠j) w : I w≠Fin.castAdd (B.b+f) z := by
      have choice : ∀ w : Fin 3,w=perm 0 ∨ w=perm 1 ∨ w=perm 2 := by
        have rule : ∀ (a b c : Fin 3), a≠b→a≠c→b≠c→∀ w,w=a∨w=b∨w=c := by decide
        exact rule (perm 0) (perm 1) (perm 2) (fun e=>(by decide : (0:Fin 3)≠1) (Ki e))
          (fun e=>(by decide : (0:Fin 3)≠2) (Ki e)) (fun e=>(by decide : (1:Fin 3)≠2) (Ki e))
      rcases choice w with h0|h1|h2
      · rw [h0,Kval.1,ia]
        intro eq
        exact zi (Fin.ext (congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) eq.symm))
      · rw [h1,Kval.2.1,ja]
        intro eq
        exact zj (Fin.ext (congrArg (fun x : Fin (B.q+(B.b+f))=>x.val) eq.symm))
      · rw [h2,Kval.2.2,lg]
        exact Ne.symm (cov_guard z d)
    have qy a : dot (P.cov j).pk.val (y a)=0 := by
      simpa only [row1,V,Fin.addCases_right] using ext (Fin.natAdd B.q (Fin.natAdd B.b a)) (extF a) (perm 1)
    have dy a : dot (v (B.D d)) (y a)=0 := by
      simpa only [row2,V,Fin.addCases_right] using ext (Fin.natAdd B.q (Fin.natAdd B.b a)) (extF a) (perm 2)
    have qm z (zi : z≠i) (zj : z≠j) : dot (P.cov j).pk.val (P.cov z).pk.val=0 := by
      simpa only [row1,V,Fin.addCases_left] using ext (Fin.castAdd (B.b+f) z) (extM z zi zj) (perm 1)
    have dm z (zi : z≠i) (zj : z≠j) : dot (v (B.D d)) (P.cov z).pk.val=0 := by
      simpa only [row2,V,Fin.addCases_left] using ext (Fin.castAdd (B.b+f) z) (extM z zi zj) (perm 2)
    rcases B.mixed_triangle_two_retained_rank_four_terminal P i j p q ij pq pi pj qi qj d iz jz tri ind
      (by omega) K0 sp y yl qy dy (qm p pi pj) (qm q qi qj) (dm p pi pj) (dm q qi qj) with win|win
    · exact Or.inl (by simpa only [show 3+f-1=2+f by omega] using win)
    · exact Or.inr (Or.inr win)
  · have M a : ∃ k : Fin B.q,I a=Fin.castAdd (B.b+f) k := by
      rcases split (I a) (Iz a) with ok|⟨d,eq⟩
      · exact ok
      · exact (has ⟨a,d,eq⟩).elim
    let p a := Classical.choose (M a)
    have pe a : I a=Fin.castAdd (B.b+f) (p a) := Classical.choose_spec (M a)
    have pv a : V (I a)=(P.cov (p a)).pk.val := by simp only [pe,V,Fin.addCases_left]
    let d : Fin B.b := Fin.cast hb.symm 0
    have pi : Function.Injective p := fun a b e=>Ii ((pe a).trans
      ((congrArg (Fin.castAdd (B.b+f)) e).trans (pe b).symm))
    have pz a : (P.cov (p a)).pk.weight=0 := by simpa only [pe,g,Fin.addCases_left] using Iz a
    have bal : coordinates (fun a=>(P.cov (p a)).pk.val) c=(fun _=>0) := (funext pv) ▸ cz
    have ort a : dot (P.cov (p a)).pk.val (v (B.D d))=0 := by
      have no i : I i≠Fin.natAdd B.q (Fin.castAdd f d) := fun eq=>has ⟨i,d,eq⟩
      simpa only [pv,V,Fin.addCases_right,Fin.addCases_left] using
        ext (Fin.natAdd B.q (Fin.castAdd f d)) no a
    have spare : ∃ l,∀ a,l≠p a := by
      have rule {q : Nat} (hq : q=4) (i j k : Fin q) : ∃ l,l≠i ∧ l≠j ∧ l≠k := by
        subst q
        exact (by decide : ∀ i j k : Fin 4,∃ l,l≠i ∧ l≠j ∧ l≠k) i j k
      obtain ⟨l,h0,h1,h2⟩ := rule hq (p 0) (p 1) (p 2)
      exact ⟨l,fun a=>by
        rcases (by decide : ∀ a : Fin 3,a=0∨a=1∨a=2) a with rfl|rfl|rfl
        · exact h0
        · exact h1
        · exact h2⟩
    obtain ⟨l,li⟩ := spare
    have rk := (B.four_tail_rank_exact hq count (p 0) (p 1) (p 2) l
      (fun h=>(by decide : (0:Fin 3)≠1) (pi h)) (fun h=>(by decide : (0:Fin 3)≠2) (pi h))
      (Ne.symm (li 0)) (fun h=>(by decide : (1:Fin 3)≠2) (pi h)) (Ne.symm (li 1)) (Ne.symm (li 2))).trans ha
    exact B.pure_triangle_rank_four_one_guard_terminal P p pi pz c cp bal l li d rk K0 sp y yl ort

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
