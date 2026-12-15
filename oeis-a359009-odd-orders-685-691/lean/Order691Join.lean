import Order691Cuts0001
import Order691Cuts0007
import Order691Cuts0013
import Order691Cuts0019
import Order691Cuts0025
import Order691Cuts0031
import Order691Cuts0037
import Order691Cuts0043
import Order691Cuts0049
import Order691Cuts0055
import Order691Cuts0061
import Order691Cuts0067
import Order691Cuts0073
import Order691Cuts0079
import Order691Cuts0085
import Order691Cuts0091
import Order691Cuts0097
import Order691Cuts0103
import Order691Cuts0109
import Order691Cuts0115
import Order691Cuts0121
import Order691Cuts0127
import Order691Cuts0133
import Order691Cuts0139
import Order691Cuts0145
import Order691Cuts0151
import Order691Cuts0157
import Order691Cuts0163
import Order691Cuts0169
import Order691Cuts0175
import Order691Cuts0181
import Order691Cuts0187
import Order691Cuts0193
import Order691Cuts0199
import Order691Cuts0205
import Order691Cuts0211
import Order691Cuts0217
import Order691Cuts0223
import Order691Cuts0229
import Order691Cuts0235
import Order691Cuts0241
import Order691Cuts0247
import Order691Cuts0253
import Order691Cuts0259
import Order691Cuts0265
import Order691Cuts0271
import Order691Cuts0277
import Order691Cuts0283
import Order691Cuts0289
import Order691Cuts0295
import Order691Cuts0301
import Order691Cuts0307
import Order691Cuts0313
import Order691Cuts0319
import Order691Cuts0325
import Order691Cuts0331
import Order691Cuts0337
import Order691Cuts0343

namespace GeneralOddShell.Order691
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
structure CheckedCut where
  d : Nat
  row : Array Cut
  ok : (List.range' d (346-d)).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt d e row[e-d]!) = true
def checkedCuts : List CheckedCut := [⟨1,row1,pass1⟩,⟨2,row2,pass2⟩,⟨3,row3,pass3⟩,⟨4,row4,pass4⟩,⟨5,row5,pass5⟩,⟨6,row6,pass6⟩,⟨7,row7,pass7⟩,⟨8,row8,pass8⟩,⟨9,row9,pass9⟩,⟨10,row10,pass10⟩,⟨11,row11,pass11⟩,⟨12,row12,pass12⟩,⟨13,row13,pass13⟩,⟨14,row14,pass14⟩,⟨15,row15,pass15⟩,⟨16,row16,pass16⟩,⟨17,row17,pass17⟩,⟨18,row18,pass18⟩,⟨19,row19,pass19⟩,⟨20,row20,pass20⟩,⟨21,row21,pass21⟩,⟨22,row22,pass22⟩,⟨23,row23,pass23⟩,⟨24,row24,pass24⟩,⟨25,row25,pass25⟩,⟨26,row26,pass26⟩,⟨27,row27,pass27⟩,⟨28,row28,pass28⟩,⟨29,row29,pass29⟩,⟨30,row30,pass30⟩,⟨31,row31,pass31⟩,⟨32,row32,pass32⟩,⟨33,row33,pass33⟩,⟨34,row34,pass34⟩,⟨35,row35,pass35⟩,⟨36,row36,pass36⟩,⟨37,row37,pass37⟩,⟨38,row38,pass38⟩,⟨39,row39,pass39⟩,⟨40,row40,pass40⟩,⟨41,row41,pass41⟩,⟨42,row42,pass42⟩,⟨43,row43,pass43⟩,⟨44,row44,pass44⟩,⟨45,row45,pass45⟩,⟨46,row46,pass46⟩,⟨47,row47,pass47⟩,⟨48,row48,pass48⟩,⟨49,row49,pass49⟩,⟨50,row50,pass50⟩,⟨51,row51,pass51⟩,⟨52,row52,pass52⟩,⟨53,row53,pass53⟩,⟨54,row54,pass54⟩,⟨55,row55,pass55⟩,⟨56,row56,pass56⟩,⟨57,row57,pass57⟩,⟨58,row58,pass58⟩,⟨59,row59,pass59⟩,⟨60,row60,pass60⟩,⟨61,row61,pass61⟩,⟨62,row62,pass62⟩,⟨63,row63,pass63⟩,⟨64,row64,pass64⟩,⟨65,row65,pass65⟩,⟨66,row66,pass66⟩,⟨67,row67,pass67⟩,⟨68,row68,pass68⟩,⟨69,row69,pass69⟩,⟨70,row70,pass70⟩,⟨71,row71,pass71⟩,⟨72,row72,pass72⟩,⟨73,row73,pass73⟩,⟨74,row74,pass74⟩,⟨75,row75,pass75⟩,⟨76,row76,pass76⟩,⟨77,row77,pass77⟩,⟨78,row78,pass78⟩,⟨79,row79,pass79⟩,⟨80,row80,pass80⟩,⟨81,row81,pass81⟩,⟨82,row82,pass82⟩,⟨83,row83,pass83⟩,⟨84,row84,pass84⟩,⟨85,row85,pass85⟩,⟨86,row86,pass86⟩,⟨87,row87,pass87⟩,⟨88,row88,pass88⟩,⟨89,row89,pass89⟩,⟨90,row90,pass90⟩,⟨91,row91,pass91⟩,⟨92,row92,pass92⟩,⟨93,row93,pass93⟩,⟨94,row94,pass94⟩,⟨95,row95,pass95⟩,⟨96,row96,pass96⟩,⟨97,row97,pass97⟩,⟨98,row98,pass98⟩,⟨99,row99,pass99⟩,⟨100,row100,pass100⟩,⟨101,row101,pass101⟩,⟨102,row102,pass102⟩,⟨103,row103,pass103⟩,⟨104,row104,pass104⟩,⟨105,row105,pass105⟩,⟨106,row106,pass106⟩,⟨107,row107,pass107⟩,⟨108,row108,pass108⟩,⟨109,row109,pass109⟩,⟨110,row110,pass110⟩,⟨111,row111,pass111⟩,⟨112,row112,pass112⟩,⟨113,row113,pass113⟩,⟨114,row114,pass114⟩,⟨115,row115,pass115⟩,⟨116,row116,pass116⟩,⟨117,row117,pass117⟩,⟨118,row118,pass118⟩,⟨119,row119,pass119⟩,⟨120,row120,pass120⟩,⟨121,row121,pass121⟩,⟨122,row122,pass122⟩,⟨123,row123,pass123⟩,⟨124,row124,pass124⟩,⟨125,row125,pass125⟩,⟨126,row126,pass126⟩,⟨127,row127,pass127⟩,⟨128,row128,pass128⟩,⟨129,row129,pass129⟩,⟨130,row130,pass130⟩,⟨131,row131,pass131⟩,⟨132,row132,pass132⟩,⟨133,row133,pass133⟩,⟨134,row134,pass134⟩,⟨135,row135,pass135⟩,⟨136,row136,pass136⟩,⟨137,row137,pass137⟩,⟨138,row138,pass138⟩,⟨139,row139,pass139⟩,⟨140,row140,pass140⟩,⟨141,row141,pass141⟩,⟨142,row142,pass142⟩,⟨143,row143,pass143⟩,⟨144,row144,pass144⟩,⟨145,row145,pass145⟩,⟨146,row146,pass146⟩,⟨147,row147,pass147⟩,⟨148,row148,pass148⟩,⟨149,row149,pass149⟩,⟨150,row150,pass150⟩,⟨151,row151,pass151⟩,⟨152,row152,pass152⟩,⟨153,row153,pass153⟩,⟨154,row154,pass154⟩,⟨155,row155,pass155⟩,⟨156,row156,pass156⟩,⟨157,row157,pass157⟩,⟨158,row158,pass158⟩,⟨159,row159,pass159⟩,⟨160,row160,pass160⟩,⟨161,row161,pass161⟩,⟨162,row162,pass162⟩,⟨163,row163,pass163⟩,⟨164,row164,pass164⟩,⟨165,row165,pass165⟩,⟨166,row166,pass166⟩,⟨167,row167,pass167⟩,⟨168,row168,pass168⟩,⟨169,row169,pass169⟩,⟨170,row170,pass170⟩,⟨171,row171,pass171⟩,⟨172,row172,pass172⟩,⟨173,row173,pass173⟩,⟨174,row174,pass174⟩,⟨175,row175,pass175⟩,⟨176,row176,pass176⟩,⟨177,row177,pass177⟩,⟨178,row178,pass178⟩,⟨179,row179,pass179⟩,⟨180,row180,pass180⟩,⟨181,row181,pass181⟩,⟨182,row182,pass182⟩,⟨183,row183,pass183⟩,⟨184,row184,pass184⟩,⟨185,row185,pass185⟩,⟨186,row186,pass186⟩,⟨187,row187,pass187⟩,⟨188,row188,pass188⟩,⟨189,row189,pass189⟩,⟨190,row190,pass190⟩,⟨191,row191,pass191⟩,⟨192,row192,pass192⟩,⟨193,row193,pass193⟩,⟨194,row194,pass194⟩,⟨195,row195,pass195⟩,⟨196,row196,pass196⟩,⟨197,row197,pass197⟩,⟨198,row198,pass198⟩,⟨199,row199,pass199⟩,⟨200,row200,pass200⟩,⟨201,row201,pass201⟩,⟨202,row202,pass202⟩,⟨203,row203,pass203⟩,⟨204,row204,pass204⟩,⟨205,row205,pass205⟩,⟨206,row206,pass206⟩,⟨207,row207,pass207⟩,⟨208,row208,pass208⟩,⟨209,row209,pass209⟩,⟨210,row210,pass210⟩,⟨211,row211,pass211⟩,⟨212,row212,pass212⟩,⟨213,row213,pass213⟩,⟨214,row214,pass214⟩,⟨215,row215,pass215⟩,⟨216,row216,pass216⟩,⟨217,row217,pass217⟩,⟨218,row218,pass218⟩,⟨219,row219,pass219⟩,⟨220,row220,pass220⟩,⟨221,row221,pass221⟩,⟨222,row222,pass222⟩,⟨223,row223,pass223⟩,⟨224,row224,pass224⟩,⟨225,row225,pass225⟩,⟨226,row226,pass226⟩,⟨227,row227,pass227⟩,⟨228,row228,pass228⟩,⟨229,row229,pass229⟩,⟨230,row230,pass230⟩,⟨231,row231,pass231⟩,⟨232,row232,pass232⟩,⟨233,row233,pass233⟩,⟨234,row234,pass234⟩,⟨235,row235,pass235⟩,⟨236,row236,pass236⟩,⟨237,row237,pass237⟩,⟨238,row238,pass238⟩,⟨239,row239,pass239⟩,⟨240,row240,pass240⟩,⟨241,row241,pass241⟩,⟨242,row242,pass242⟩,⟨243,row243,pass243⟩,⟨244,row244,pass244⟩,⟨245,row245,pass245⟩,⟨246,row246,pass246⟩,⟨247,row247,pass247⟩,⟨248,row248,pass248⟩,⟨249,row249,pass249⟩,⟨250,row250,pass250⟩,⟨251,row251,pass251⟩,⟨252,row252,pass252⟩,⟨253,row253,pass253⟩,⟨254,row254,pass254⟩,⟨255,row255,pass255⟩,⟨256,row256,pass256⟩,⟨257,row257,pass257⟩,⟨258,row258,pass258⟩,⟨259,row259,pass259⟩,⟨260,row260,pass260⟩,⟨261,row261,pass261⟩,⟨262,row262,pass262⟩,⟨263,row263,pass263⟩,⟨264,row264,pass264⟩,⟨265,row265,pass265⟩,⟨266,row266,pass266⟩,⟨267,row267,pass267⟩,⟨268,row268,pass268⟩,⟨269,row269,pass269⟩,⟨270,row270,pass270⟩,⟨271,row271,pass271⟩,⟨272,row272,pass272⟩,⟨273,row273,pass273⟩,⟨274,row274,pass274⟩,⟨275,row275,pass275⟩,⟨276,row276,pass276⟩,⟨277,row277,pass277⟩,⟨278,row278,pass278⟩,⟨279,row279,pass279⟩,⟨280,row280,pass280⟩,⟨281,row281,pass281⟩,⟨282,row282,pass282⟩,⟨283,row283,pass283⟩,⟨284,row284,pass284⟩,⟨285,row285,pass285⟩,⟨286,row286,pass286⟩,⟨287,row287,pass287⟩,⟨288,row288,pass288⟩,⟨289,row289,pass289⟩,⟨290,row290,pass290⟩,⟨291,row291,pass291⟩,⟨292,row292,pass292⟩,⟨293,row293,pass293⟩,⟨294,row294,pass294⟩,⟨295,row295,pass295⟩,⟨296,row296,pass296⟩,⟨297,row297,pass297⟩,⟨298,row298,pass298⟩,⟨299,row299,pass299⟩,⟨300,row300,pass300⟩,⟨301,row301,pass301⟩,⟨302,row302,pass302⟩,⟨303,row303,pass303⟩,⟨304,row304,pass304⟩,⟨305,row305,pass305⟩,⟨306,row306,pass306⟩,⟨307,row307,pass307⟩,⟨308,row308,pass308⟩,⟨309,row309,pass309⟩,⟨310,row310,pass310⟩,⟨311,row311,pass311⟩,⟨312,row312,pass312⟩,⟨313,row313,pass313⟩,⟨314,row314,pass314⟩,⟨315,row315,pass315⟩,⟨316,row316,pass316⟩,⟨317,row317,pass317⟩,⟨318,row318,pass318⟩,⟨319,row319,pass319⟩,⟨320,row320,pass320⟩,⟨321,row321,pass321⟩,⟨322,row322,pass322⟩,⟨323,row323,pass323⟩,⟨324,row324,pass324⟩,⟨325,row325,pass325⟩,⟨326,row326,pass326⟩,⟨327,row327,pass327⟩,⟨328,row328,pass328⟩,⟨329,row329,pass329⟩,⟨330,row330,pass330⟩,⟨331,row331,pass331⟩,⟨332,row332,pass332⟩,⟨333,row333,pass333⟩,⟨334,row334,pass334⟩,⟨335,row335,pass335⟩,⟨336,row336,pass336⟩,⟨337,row337,pass337⟩,⟨338,row338,pass338⟩,⟨339,row339,pass339⟩,⟨340,row340,pass340⟩,⟨341,row341,pass341⟩,⟨342,row342,pass342⟩,⟨343,row343,pass343⟩,⟨344,row344,pass344⟩,⟨345,row345,pass345⟩]
theorem testedTags : checkedCuts.map CheckedCut.d=List.range' 1 345 := rfl
def cuts (d e : Nat) : Cut :=
  ((checkedCuts[d-1]?).map CheckedCut.row |>.getD #[])[e-d]!
theorem cutOK (d e : Nat) (dp : 0<d) (de : d≤e) (en : e≤691/2) :
    GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt d e (cuts d e)=true := by
  have len : checkedCuts.length=345 := by
    have H := congrArg List.length testedTags
    simpa only [List.length_map,List.length_range'] using H
  have n : d-1<checkedCuts.length := by omega
  let w := checkedCuts[d-1]'n
  have wD : w.d=d := by
    have H := congrArg (fun L : List Nat => L[d-1]?) testedTags
    rw [List.getElem?_map,List.getElem?_eq_getElem n] at H
    have B : d-1<(List.range' 1 345).length := by simp;omega
    rw [List.getElem?_eq_getElem B] at H
    have Z : (List.range' 1 345)[d-1]'B=d := by rw [List.getElem_range'];omega
    rw [Z] at H
    exact Option.some.inj H
  have me : e ∈ List.range' w.d (346-w.d) := by
    rw [wD]
    exact List.mem_range'.mpr ⟨e-d,by omega,by omega⟩
  have q := List.all_eq_true.mp w.ok e me
  rw [wD] at q
  have eq : cuts d e=w.row[e-d]! := by simp only [cuts,List.getElem?_eq_getElem n];rfl
  rwa [eq]
def admitted (d : Nat) : List (Nat×Nat) :=
  (List.range' d (346-d)).flatMap fun e =>
    let u := cuts d e
    (List.range' (cutL u) (cutM u-cutL u) ++ List.range' (cutK u) (cutH u-cutK u)).map fun i=>(e,i)
theorem admitted_mem {d e i : Nat} (de : d≤e) (en : e≤345) (hit : CutHits (cuts d e) i) :
    (e,i)∈admitted d := by
  apply List.mem_flatMap.mpr
  refine ⟨e,List.mem_range'.mpr ⟨e-d,by omega,by omega⟩,List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  rcases hit with h|h
  · exact List.mem_append.mpr (Or.inl (List.mem_range'.mpr ⟨i-cutL (cuts d e),by omega,by omega⟩))
  · exact List.mem_append.mpr (Or.inr (List.mem_range'.mpr ⟨i-cutK (cuts d e),by omega,by omega⟩))
structure Resid (d : Nat) where
  e : Nat
  i : Nat
  cert : ResidualCertificate S base.vertexBoxes (0,d) (normalizedOther 691 d e i)
def Resid.key {d} (r : Resid d) : Nat×Nat := (r.e,r.i)
structure CheckedResid where
  d : Nat
  entries : List (Resid d)
  covered : entries.map Resid.key=admitted d

end GeneralOddShell.Order691
