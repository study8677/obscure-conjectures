import FastPhaseData00
import FastPhaseData01
import FastPhaseData02
import FastPhaseData03
import FastPhaseData04
import FastPhaseData05
import FastPhaseData06
import FastPhaseData07
import FastPhaseData08
import FastPhaseData09
import FastPhaseData10
import FastPhaseData11
import FastPhaseData12
import FastPhaseData13
import FastPhaseData14
import FastPhaseData15
import FastPhaseData16
import FastPhaseData17
import FastPhaseData18
import FastPhaseData19
import FastPhaseData20
import FastPhaseData21
import FastPhaseData22
import FastPhaseData23
import FastPhaseData24
import FastPhaseData25
import FastPhaseData26
import FastPhaseData27
import FastPhaseData28
import FastPhaseData29
import FastPhaseData30
import FastPhaseData31
import FastPhaseData32
import FastPhaseData33
import FastPhaseData34
import FastPhaseData35
import FastPhaseData36
import RootBoxCutTable1155
namespace Recovery1155
open IntCap
deriving instance DecidableEq for I, V
def fastPhase1155 (j : Nat) : V :=
  if j<1156 then
    let k := j%32
    match j/32 with
    | 0 => fastBlock00[k]!
    | 1 => fastBlock01[k]!
    | 2 => fastBlock02[k]!
    | 3 => fastBlock03[k]!
    | 4 => fastBlock04[k]!
    | 5 => fastBlock05[k]!
    | 6 => fastBlock06[k]!
    | 7 => fastBlock07[k]!
    | 8 => fastBlock08[k]!
    | 9 => fastBlock09[k]!
    | 10 => fastBlock10[k]!
    | 11 => fastBlock11[k]!
    | 12 => fastBlock12[k]!
    | 13 => fastBlock13[k]!
    | 14 => fastBlock14[k]!
    | 15 => fastBlock15[k]!
    | 16 => fastBlock16[k]!
    | 17 => fastBlock17[k]!
    | 18 => fastBlock18[k]!
    | 19 => fastBlock19[k]!
    | 20 => fastBlock20[k]!
    | 21 => fastBlock21[k]!
    | 22 => fastBlock22[k]!
    | 23 => fastBlock23[k]!
    | 24 => fastBlock24[k]!
    | 25 => fastBlock25[k]!
    | 26 => fastBlock26[k]!
    | 27 => fastBlock27[k]!
    | 28 => fastBlock28[k]!
    | 29 => fastBlock29[k]!
    | 30 => fastBlock30[k]!
    | 31 => fastBlock31[k]!
    | 32 => fastBlock32[k]!
    | 33 => fastBlock33[k]!
    | 34 => fastBlock34[k]!
    | 35 => fastBlock35[k]!
    | 36 => fastBlock36[k]!
    | _ => cachedPhaseRaw j
  else cachedPhaseRaw j

def fastRootCutOK (d e : Nat) (u : Cut) : Bool :=
  let p := fastPhase1155 d
  let q := fastPhase1155 e
  rawCutOf d e (iscale 2 p.x) (iscale 2 q.x) (iscale 2 p.y) (iscale 2 q.y)
    (fun j=>(fastPhase1155 j).x) (fastPhase1155 3).x u

def fastRootRowOK (d : Nat) (row : List Cut) :=
  decide (row.length=578-d) &&
    row.zipIdx.all (fun ⟨c,i⟩ => fastRootCutOK d (d+i) c)
end Recovery1155
