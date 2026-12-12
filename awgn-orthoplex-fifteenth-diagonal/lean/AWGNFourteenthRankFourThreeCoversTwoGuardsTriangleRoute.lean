import AWGNFourteenthMixedTriangleOneRetainedOneGuardRankFourTerminal
import AWGNFourteenthRankFourThreeCoversInitialBothGuards
import AWGNFourteenthFourTailPureTriangleNoTwoExteriorGuards
import AWGNFourteenthFiveTailGuardNoExteriorPlane
import AWGNFourteenthThreeTailRankExact
import AWGNFourteenthRankFourLoneGuardTriangleDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors finSum)

private theorem fin3_cases : ∀ l : Fin 3,l=0 ∨ l=1 ∨ l=2 := by decide

private theorem five_tail_choose_one_of_three {q : Nat} (hq : q=3) (i j : Fin q) :
    ∃ p,p≠i ∧ p≠j := by
  subst q
  exact (by decide : ∀ i j : Fin 3,∃ p,p≠i ∧ p≠j) i j

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_three_covers_two_guards_triangle_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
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
  by_cases both : ∃ i : Fin B.q,∀ a,∃ b,B.onePairTwoGuardIndices hb i b=I a
  · obtain ⟨i,inc⟩ := both
    obtain ⟨iz,r,rp,eq⟩ := B.all_guards_initial_balance hb i P y I c Ii Iz cp cz bas inc
    rcases B.rank_four_three_covers_initial_both_guards hq hb ha count i P K0 sp y yl iz r rp eq with win|win
    · exact Or.inl (by simpa only [Nat.add_comm f 2] using win)
    · exact Or.inr (Or.inr win)
  have G (d : Fin B.b) : ∃ e : Fin B.b,e≠d := by
    obtain ⟨e,ed⟩ := (by decide : ∀ d : Fin 2,∃ e,e≠d) (Fin.cast hb d)
    exact ⟨Fin.cast hb.symm e,fun h=>ed (Fin.ext (congrArg (fun a : Fin B.b=>a.val) h))⟩
  have two (d e d' : Fin B.b) (de : d≠e) : d'=d ∨ d'=e := by
    have uncast (a b : Fin B.b) (p : Fin.cast hb a=Fin.cast hb b) : a=b :=
      Fin.ext (congrArg (fun a : Fin 2=>a.val) p)
    have dd := (by decide : ∀ d e d' : Fin 2,d≠e→d'=d∨d'=e)
      (Fin.cast hb d) (Fin.cast hb e) (Fin.cast hb d') (fun p=>de (uncast d e p))
    exact dd.imp (uncast d' d) (uncast d' e)
  have hitGuard (d e : Fin B.b)
      (eq : Fin.natAdd B.q (Fin.castAdd f d)=Fin.natAdd B.q (Fin.castAdd f e)) : d=e := by
    apply Fin.ext
    have h := congrArg (fun a : Fin (B.q+(B.b+f))=>a.val) eq
    change B.q+d.val=B.q+e.val at h
    omega
  have onlyGuard (l : Fin 3) (d : Fin B.b)
      (ld : I l=Fin.natAdd B.q (Fin.castAdd f d)) (a : Fin 3) (al : a≠l) (e : Fin B.b)
      (ae : I a=Fin.natAdd B.q (Fin.castAdd f e)) : False := by
    have de : d≠e := fun p=>al (Ii (ae.trans ((congrArg (fun d=>Fin.natAdd B.q (Fin.castAdd f d)) p.symm).trans ld.symm)))
    obtain ⟨w,wl,wa⟩ := (by decide : ∀ l a : Fin 3,∃ w,w≠l∧w≠a) l a
    have cover : ∃ k,I w=Fin.castAdd (B.b+f) k := by
      rcases split (I w) (Iz w) with ok|⟨d',we⟩
      · exact ok
      · rcases two d e d' de with rfl|rfl
        · exact (wl (Ii (we.trans ld.symm))).elim
        · exact (wa (Ii (we.trans ae.symm))).elim
    obtain ⟨k,wk⟩ := cover
    apply both
    refine ⟨k,fun z=>?_⟩
    rcases (by decide : ∀ l a w : Fin 3,l≠a→w≠l→w≠a→∀ z,z=l∨z=a∨z=w) l a w (Ne.symm al) wl wa z with rfl|rfl|rfl
    · refine ⟨(Fin.cast hb d).succ,?_⟩
      simpa only [onePairTwoGuardIndices,Fin.cases_succ,Fin.cast_cast,Fin.cast_refl,id_eq] using ld.symm
    · refine ⟨(Fin.cast hb e).succ,?_⟩
      simpa only [onePairTwoGuardIndices,Fin.cases_succ,Fin.cast_cast,Fin.cast_refl,id_eq] using ae.symm
    · exact ⟨0,wk.symm⟩
  by_cases has : ∃ l : Fin 3,∃ d : Fin B.b,I l=Fin.natAdd B.q (Fin.castAdd f d)
  · obtain ⟨l,d,lg⟩ := has
    let u := omitFamilyIndex l
    have ui : Function.Injective u := omitFamilyIndex_inj l
    have un a : u a≠l := omitFamilyIndex_not l a
    have isMacro a : ∃ b,I (u a)=Fin.castAdd (B.b+f) b := by
      rcases split (I (u a)) (Iz (u a)) with m|⟨d',eq⟩
      · exact m
      · exact (onlyGuard l d lg (u a) (un a) d' eq).elim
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
    obtain ⟨p,pi,pj⟩ := five_tail_choose_one_of_three hq i j
    have rank := (B.three_tail_rank_exact count hq i j p ij (Ne.symm pi) (Ne.symm pj)).trans ha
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
    obtain ⟨g',gd⟩ := G d
    have exg w : I w≠Fin.natAdd B.q (Fin.castAdd f g') := by
      intro eg
      by_cases el : w=l
      · subst w
        exact gd (hitGuard g' d (eg.symm.trans lg))
      · exact onlyGuard l d lg w el g' eg
    have qg : dot (P.cov j).pk.val (v (B.D g'))=0 := by
      simpa only [row1,V,Fin.addCases_right,Fin.addCases_left] using
        ext (Fin.natAdd B.q (Fin.castAdd f g')) exg (perm 1)
    have dg : dot (v (B.D d)) (v (B.D g'))=0 := by
      simpa only [row2,V,Fin.addCases_right,Fin.addCases_left] using
        ext (Fin.natAdd B.q (Fin.castAdd f g')) exg (perm 2)
    exact B.mixed_triangle_one_retained_one_guard_rank_four_terminal P i j p ij pi pj d g' gd iz jz tri ind
      rank K0 sp y yl qy dy (qm p pi pj) (dm p pi pj) qg dg
  · have M a : ∃ k : Fin B.q,I a=Fin.castAdd (B.b+f) k := by
      rcases split (I a) (Iz a) with ok|⟨d,eq⟩
      · exact ok
      · exact (has ⟨a,d,eq⟩).elim
    let p a := Classical.choose (M a)
    have pe a : I a=Fin.castAdd (B.b+f) (p a) := Classical.choose_spec (M a)
    have pv a : V (I a)=(P.cov (p a)).pk.val := by simp only [pe,V,Fin.addCases_left]
    let J := fun a : Fin 2=>p (omitFamilyIndex (0:Fin 3) a)
    have Ji : CoordinateIndependent (fun a=>(P.cov (J a)).pk.val) := by
      simpa only [pv,J] using bas 0
    have ort a (d : Fin B.b) : dot (P.cov (J a)).pk.val (v (B.D d))=0 := by
      have no i : I i≠Fin.natAdd B.q (Fin.castAdd f d) := fun eq=>has ⟨i,d,eq⟩
      simpa only [pv,V,Fin.addCases_right,Fin.addCases_left,J] using
        ext (Fin.natAdd B.q (Fin.castAdd f d)) no (omitFamilyIndex (0:Fin 3) a)
    exact (B.four_tail_pure_triangle_no_two_exterior_guards ha hb P y yl J Ji ort).elim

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
