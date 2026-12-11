import AWGNTwelfthRankThreeOpposedProperGuardTerminal
import AWGNTwelfthRankThreeOpposedProperGuardDispatch
import AWGNTwelfthRankThreeOpposedActualEntry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

private theorem independent_guard_row_has_positive_square {b d : Nat}
    (V : Fin b→Fin d→R) (VI : CoordinateIndependent V) (a : Fin b) : 0<dot (V a) (V a) := by
  classical
  have nonneg := AwgnFieldProjection.dot_self_nonneg (V a)
  apply Classical.byContradiction
  intro no
  have z := AwgnFieldProjection.dot_self_eq_zero (V a) (by grind only)
  let c : Fin b→R := fun j=>if j=a then 1 else 0
  have C l : coordinates V c l=0 := by
    change finSum (fun j=>c j*V j l)=0
    have e : (fun j=>c j*V j l)=(fun _=>0) := by
      funext j
      by_cases e : j=a
      · subst j;rw [z l,AwgnFieldToolkit.mul_zero]
      · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
    rw [e,AwgnFieldProjection.finSum_zero]
  have D := VI c C a
  simp only [c,ite_true] at D
  grind only

set_option maxHeartbeats 2000000 in
theorem RankThreeOpposedTwoGuardPacket.all_guards_finished {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H)
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u))) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
      Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  let Goal := Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F)
  let d := fun a : Fin 2=>Fin.cast hb.symm a
  let D := fun a=>v (B.D (d a))
  let p := (P.cov k).pk
  let L : Fin (2+f)→Fin (n+6)→R := Fin.addCases (m:=2) (Fin.cases R0.x (fun _ : Fin 1=>p.val)) y
  let w : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases R0.Ω (fun _ : Fin 1=>p.weight)) (fun _=>1)
  let h0 := Fin.castAdd f (0:Fin 2)
  let h1 := Fin.castAdd f (1:Fin 2)
  let F := fun u : Fin f=>Fin.natAdd 2 u
  have ne : h0≠h1 := fun e=>(by decide : (0:Nat)≠1) (congrArg Fin.val e)
  have fd0 u : F u≠h0 := by intro e;have H:=congrArg Fin.val e;change 2+u.val=0 at H;omega
  have fd1 u : F u≠h1 := by intro e;have H:=congrArg Fin.val e;change 2+u.val=1 at H;omega
  have only b (bz : w b=0) : b=h0 ∨ b=h1 := by
    revert bz
    refine Fin.addCases (motive:=fun b=>w b=0→b=h0 ∨ b=h1) ?_ ?_ b
    · intro b _
      exact Fin.cases (motive:=fun b=>Fin.castAdd f b=h0 ∨ Fin.castAdd f b=h1)
        (Or.inl rfl) (fun i=>Or.inr (congrArg (Fin.castAdd f) (congrArg Fin.succ (Subsingleton.elim i 0)))) b
    · intro u z
      have z0 : (1:R)=0 := by simpa only [w,Fin.addCases_right] using z
      grind only
  let one := (show (1:Fin 2)=(0:Fin 1).succ from rfl)
  have dx a a' (n : a≠a') : d a≠d a' := fun e=>n (Fin.ext (congrArg (fun j : Fin B.b=>j.val) e))
  have norm a : 0<dot (D a) (D a) := independent_guard_row_has_positive_square _ B.dd (d a)
  have head (a a' : Fin 2) (an : a≠a') (ort : dot (D a) (D a')=0) (c : R) (cp : 0<c)
      (wz : w h0=0) (cx : L h0=(fun u=> -(c*D a u))) (kd : dot (D a) (L h1)=0)
      (yd : ∀ u,dot (D a) (L (F u))=0) : Goal :=
    R0.head_first_proper_guard_closes oldG ki kj rank hb qd yl K0 sp (d a) (d a') (dx a a' an)
      ort (norm a) (norm a') iz jz r rp old wz c cp cx
      (by simpa only [L,h1,Fin.addCases_left,one,Fin.cases_succ] using kd)
      (fun a=>by simpa only [L,F,Fin.addCases_right] using yd a)
  have retained (a a' : Fin 2) (an : a≠a') (ort : dot (D a) (D a')=0) (c : R) (cp : 0<c)
      (wz : w h1=0) (cx : L h1=(fun u=> -(c*D a u))) (kd : dot (D a) (L h0)=0)
      (yd : ∀ u,dot (D a) (L (F u))=0) : Goal :=
    R0.retained_first_proper_guard_closes oldG ki kj rank hb qd yl K0 sp (d a) (d a') (dx a a' an)
      ort (norm a) (norm a') iz jz r rp old
      (by simpa only [w,h1,Fin.addCases_left,one,Fin.cases_succ] using wz) c cp
      (by simpa only [L,h1,Fin.addCases_left,one,Fin.cases_succ] using cx) kd
      (fun a=>by simpa only [L,F,Fin.addCases_right] using yd a)
  rcases R0.full_or_proper_guard_dispatch oldG ki kj rank hb qd K0 sp yl iz jz r rp old with wil|wes|proper|both
  · exact Or.inl wil
  · exact Or.inr wes
  · obtain ⟨b,a,a',c,an,ort,cp,bz,cx,rest⟩ := proper
    rcases only b bz with bh|bh
    · subst b
      exact head a a' an ort c cp bz cx (rest h1 (Ne.symm ne)).2 (fun u=>(rest (F u) (fd0 u)).2)
    · subst b
      exact retained a a' an ort c cp bz cx (rest h0 ne).2 (fun u=>(rest (F u) (fd1 u)).2)
  · obtain ⟨b,b',a,a',c,c',bn,an,ort,cp,c'p,bz,b'z,cx,c'x,rest⟩ := both
    rcases only b bz with bh|bh <;> rcases only b' b'z with b'h|b'h
    · exact (bn (bh.trans b'h.symm)).elim
    · subst b;subst b'
      have x : dot (D a) (L h1)=0 := by
        have rel : L h1=(fun u=> -(c'*D a' u)) := c'x
        rw [rel,negative_vector_dot_right,dot_scale_right_real,ort]
        grind only
      exact head a a' an ort c cp bz cx x (fun u=>by
        have z : L (F u)=(fun _=>0) := (rest (F u) (fd0 u) (fd1 u)).2
        rw [z,AwgnFieldProjection.dot_zero_right])
    · subst b;subst b'
      have ort' := (dot_comm (D a') (D a)).trans ort
      have x : dot (D a') (L h1)=0 := by
        have rel : L h1=(fun u=> -(c*D a u)) := cx
        rw [rel,negative_vector_dot_right,dot_scale_right_real,ort']
        grind only
      exact head a' a (Ne.symm an) ort' c' c'p b'z c'x x (fun u=>by
        have z : L (F u)=(fun _=>0) := (rest (F u) (fd1 u) (fd0 u)).2
        rw [z,AwgnFieldProjection.dot_zero_right])
    · exact (bn (bh.trans b'h.symm)).elim

set_option maxHeartbeats 850000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_opposed_pair_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
      Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  obtain ⟨H,HG,qd,⟨Q⟩⟩ := B.rank_three_opposed_pair_prepared_entry P i j k ij ki kj iz jz r rp old K0 sp y yl
  exact Q.all_guards_finished HG ki kj rank hb qd yl K0 sp iz jz r rp old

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
