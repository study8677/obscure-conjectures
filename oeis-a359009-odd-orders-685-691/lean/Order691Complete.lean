import Order691Residual0001
import Order691Residual0013
import Order691Residual0025
import Order691Residual0037
import Order691Residual0049
import Order691Residual0061
import Order691Residual0073
import Order691Residual0085
import Order691Residual0097
import Order691Residual0109
import Order691Residual0121
import Order691Residual0133
import Order691Residual0145
import Order691Residual0157
import Order691Residual0169
import Order691Residual0181
import Order691Residual0193
import Order691Residual0205
import Order691Residual0217
import Order691Residual0229
import Order691Residual0241
import Order691Residual0253
import Order691Residual0265
import Order691Residual0277
import Order691Residual0289
import Order691Residual0301
import Order691Residual0313
import Order691Residual0325
import Order691Residual0337

namespace GeneralOddShell.Order691
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def checkedResid : List CheckedResid := [⟨1,witnesses1,cover1⟩,⟨2,witnesses2,cover2⟩,⟨3,witnesses3,cover3⟩,⟨4,witnesses4,cover4⟩,⟨5,witnesses5,cover5⟩,⟨6,witnesses6,cover6⟩,⟨7,witnesses7,cover7⟩,⟨8,witnesses8,cover8⟩,⟨9,witnesses9,cover9⟩,⟨10,witnesses10,cover10⟩,⟨11,witnesses11,cover11⟩,⟨12,witnesses12,cover12⟩,⟨13,witnesses13,cover13⟩,⟨14,witnesses14,cover14⟩,⟨15,witnesses15,cover15⟩,⟨16,witnesses16,cover16⟩,⟨17,witnesses17,cover17⟩,⟨18,witnesses18,cover18⟩,⟨19,witnesses19,cover19⟩,⟨20,witnesses20,cover20⟩,⟨21,witnesses21,cover21⟩,⟨22,witnesses22,cover22⟩,⟨23,witnesses23,cover23⟩,⟨24,witnesses24,cover24⟩,⟨25,witnesses25,cover25⟩,⟨26,witnesses26,cover26⟩,⟨27,witnesses27,cover27⟩,⟨28,witnesses28,cover28⟩,⟨29,witnesses29,cover29⟩,⟨30,witnesses30,cover30⟩,⟨31,witnesses31,cover31⟩,⟨32,witnesses32,cover32⟩,⟨33,witnesses33,cover33⟩,⟨34,witnesses34,cover34⟩,⟨35,witnesses35,cover35⟩,⟨36,witnesses36,cover36⟩,⟨37,witnesses37,cover37⟩,⟨38,witnesses38,cover38⟩,⟨39,witnesses39,cover39⟩,⟨40,witnesses40,cover40⟩,⟨41,witnesses41,cover41⟩,⟨42,witnesses42,cover42⟩,⟨43,witnesses43,cover43⟩,⟨44,witnesses44,cover44⟩,⟨45,witnesses45,cover45⟩,⟨46,witnesses46,cover46⟩,⟨47,witnesses47,cover47⟩,⟨48,witnesses48,cover48⟩,⟨49,witnesses49,cover49⟩,⟨50,witnesses50,cover50⟩,⟨51,witnesses51,cover51⟩,⟨52,witnesses52,cover52⟩,⟨53,witnesses53,cover53⟩,⟨54,witnesses54,cover54⟩,⟨55,witnesses55,cover55⟩,⟨56,witnesses56,cover56⟩,⟨57,witnesses57,cover57⟩,⟨58,witnesses58,cover58⟩,⟨59,witnesses59,cover59⟩,⟨60,witnesses60,cover60⟩,⟨61,witnesses61,cover61⟩,⟨62,witnesses62,cover62⟩,⟨63,witnesses63,cover63⟩,⟨64,witnesses64,cover64⟩,⟨65,witnesses65,cover65⟩,⟨66,witnesses66,cover66⟩,⟨67,witnesses67,cover67⟩,⟨68,witnesses68,cover68⟩,⟨69,witnesses69,cover69⟩,⟨70,witnesses70,cover70⟩,⟨71,witnesses71,cover71⟩,⟨72,witnesses72,cover72⟩,⟨73,witnesses73,cover73⟩,⟨74,witnesses74,cover74⟩,⟨75,witnesses75,cover75⟩,⟨76,witnesses76,cover76⟩,⟨77,witnesses77,cover77⟩,⟨78,witnesses78,cover78⟩,⟨79,witnesses79,cover79⟩,⟨80,witnesses80,cover80⟩,⟨81,witnesses81,cover81⟩,⟨82,witnesses82,cover82⟩,⟨83,witnesses83,cover83⟩,⟨84,witnesses84,cover84⟩,⟨85,witnesses85,cover85⟩,⟨86,witnesses86,cover86⟩,⟨87,witnesses87,cover87⟩,⟨88,witnesses88,cover88⟩,⟨89,witnesses89,cover89⟩,⟨90,witnesses90,cover90⟩,⟨91,witnesses91,cover91⟩,⟨92,witnesses92,cover92⟩,⟨93,witnesses93,cover93⟩,⟨94,witnesses94,cover94⟩,⟨95,witnesses95,cover95⟩,⟨96,witnesses96,cover96⟩,⟨97,witnesses97,cover97⟩,⟨98,witnesses98,cover98⟩,⟨99,witnesses99,cover99⟩,⟨100,witnesses100,cover100⟩,⟨101,witnesses101,cover101⟩,⟨102,witnesses102,cover102⟩,⟨103,witnesses103,cover103⟩,⟨104,witnesses104,cover104⟩,⟨105,witnesses105,cover105⟩,⟨106,witnesses106,cover106⟩,⟨107,witnesses107,cover107⟩,⟨108,witnesses108,cover108⟩,⟨109,witnesses109,cover109⟩,⟨110,witnesses110,cover110⟩,⟨111,witnesses111,cover111⟩,⟨112,witnesses112,cover112⟩,⟨113,witnesses113,cover113⟩,⟨114,witnesses114,cover114⟩,⟨115,witnesses115,cover115⟩,⟨116,witnesses116,cover116⟩,⟨117,witnesses117,cover117⟩,⟨118,witnesses118,cover118⟩,⟨119,witnesses119,cover119⟩,⟨120,witnesses120,cover120⟩,⟨121,witnesses121,cover121⟩,⟨122,witnesses122,cover122⟩,⟨123,witnesses123,cover123⟩,⟨124,witnesses124,cover124⟩,⟨125,witnesses125,cover125⟩,⟨126,witnesses126,cover126⟩,⟨127,witnesses127,cover127⟩,⟨128,witnesses128,cover128⟩,⟨129,witnesses129,cover129⟩,⟨130,witnesses130,cover130⟩,⟨131,witnesses131,cover131⟩,⟨132,witnesses132,cover132⟩,⟨133,witnesses133,cover133⟩,⟨134,witnesses134,cover134⟩,⟨135,witnesses135,cover135⟩,⟨136,witnesses136,cover136⟩,⟨137,witnesses137,cover137⟩,⟨138,witnesses138,cover138⟩,⟨139,witnesses139,cover139⟩,⟨140,witnesses140,cover140⟩,⟨141,witnesses141,cover141⟩,⟨142,witnesses142,cover142⟩,⟨143,witnesses143,cover143⟩,⟨144,witnesses144,cover144⟩,⟨145,witnesses145,cover145⟩,⟨146,witnesses146,cover146⟩,⟨147,witnesses147,cover147⟩,⟨148,witnesses148,cover148⟩,⟨149,witnesses149,cover149⟩,⟨150,witnesses150,cover150⟩,⟨151,witnesses151,cover151⟩,⟨152,witnesses152,cover152⟩,⟨153,witnesses153,cover153⟩,⟨154,witnesses154,cover154⟩,⟨155,witnesses155,cover155⟩,⟨156,witnesses156,cover156⟩,⟨157,witnesses157,cover157⟩,⟨158,witnesses158,cover158⟩,⟨159,witnesses159,cover159⟩,⟨160,witnesses160,cover160⟩,⟨161,witnesses161,cover161⟩,⟨162,witnesses162,cover162⟩,⟨163,witnesses163,cover163⟩,⟨164,witnesses164,cover164⟩,⟨165,witnesses165,cover165⟩,⟨166,witnesses166,cover166⟩,⟨167,witnesses167,cover167⟩,⟨168,witnesses168,cover168⟩,⟨169,witnesses169,cover169⟩,⟨170,witnesses170,cover170⟩,⟨171,witnesses171,cover171⟩,⟨172,witnesses172,cover172⟩,⟨173,witnesses173,cover173⟩,⟨174,witnesses174,cover174⟩,⟨175,witnesses175,cover175⟩,⟨176,witnesses176,cover176⟩,⟨177,witnesses177,cover177⟩,⟨178,witnesses178,cover178⟩,⟨179,witnesses179,cover179⟩,⟨180,witnesses180,cover180⟩,⟨181,witnesses181,cover181⟩,⟨182,witnesses182,cover182⟩,⟨183,witnesses183,cover183⟩,⟨184,witnesses184,cover184⟩,⟨185,witnesses185,cover185⟩,⟨186,witnesses186,cover186⟩,⟨187,witnesses187,cover187⟩,⟨188,witnesses188,cover188⟩,⟨189,witnesses189,cover189⟩,⟨190,witnesses190,cover190⟩,⟨191,witnesses191,cover191⟩,⟨192,witnesses192,cover192⟩,⟨193,witnesses193,cover193⟩,⟨194,witnesses194,cover194⟩,⟨195,witnesses195,cover195⟩,⟨196,witnesses196,cover196⟩,⟨197,witnesses197,cover197⟩,⟨198,witnesses198,cover198⟩,⟨199,witnesses199,cover199⟩,⟨200,witnesses200,cover200⟩,⟨201,witnesses201,cover201⟩,⟨202,witnesses202,cover202⟩,⟨203,witnesses203,cover203⟩,⟨204,witnesses204,cover204⟩,⟨205,witnesses205,cover205⟩,⟨206,witnesses206,cover206⟩,⟨207,witnesses207,cover207⟩,⟨208,witnesses208,cover208⟩,⟨209,witnesses209,cover209⟩,⟨210,witnesses210,cover210⟩,⟨211,witnesses211,cover211⟩,⟨212,witnesses212,cover212⟩,⟨213,witnesses213,cover213⟩,⟨214,witnesses214,cover214⟩,⟨215,witnesses215,cover215⟩,⟨216,witnesses216,cover216⟩,⟨217,witnesses217,cover217⟩,⟨218,witnesses218,cover218⟩,⟨219,witnesses219,cover219⟩,⟨220,witnesses220,cover220⟩,⟨221,witnesses221,cover221⟩,⟨222,witnesses222,cover222⟩,⟨223,witnesses223,cover223⟩,⟨224,witnesses224,cover224⟩,⟨225,witnesses225,cover225⟩,⟨226,witnesses226,cover226⟩,⟨227,witnesses227,cover227⟩,⟨228,witnesses228,cover228⟩,⟨229,witnesses229,cover229⟩,⟨230,witnesses230,cover230⟩,⟨231,witnesses231,cover231⟩,⟨232,witnesses232,cover232⟩,⟨233,witnesses233,cover233⟩,⟨234,witnesses234,cover234⟩,⟨235,witnesses235,cover235⟩,⟨236,witnesses236,cover236⟩,⟨237,witnesses237,cover237⟩,⟨238,witnesses238,cover238⟩,⟨239,witnesses239,cover239⟩,⟨240,witnesses240,cover240⟩,⟨241,witnesses241,cover241⟩,⟨242,witnesses242,cover242⟩,⟨243,witnesses243,cover243⟩,⟨244,witnesses244,cover244⟩,⟨245,witnesses245,cover245⟩,⟨246,witnesses246,cover246⟩,⟨247,witnesses247,cover247⟩,⟨248,witnesses248,cover248⟩,⟨249,witnesses249,cover249⟩,⟨250,witnesses250,cover250⟩,⟨251,witnesses251,cover251⟩,⟨252,witnesses252,cover252⟩,⟨253,witnesses253,cover253⟩,⟨254,witnesses254,cover254⟩,⟨255,witnesses255,cover255⟩,⟨256,witnesses256,cover256⟩,⟨257,witnesses257,cover257⟩,⟨258,witnesses258,cover258⟩,⟨259,witnesses259,cover259⟩,⟨260,witnesses260,cover260⟩,⟨261,witnesses261,cover261⟩,⟨262,witnesses262,cover262⟩,⟨263,witnesses263,cover263⟩,⟨264,witnesses264,cover264⟩,⟨265,witnesses265,cover265⟩,⟨266,witnesses266,cover266⟩,⟨267,witnesses267,cover267⟩,⟨268,witnesses268,cover268⟩,⟨269,witnesses269,cover269⟩,⟨270,witnesses270,cover270⟩,⟨271,witnesses271,cover271⟩,⟨272,witnesses272,cover272⟩,⟨273,witnesses273,cover273⟩,⟨274,witnesses274,cover274⟩,⟨275,witnesses275,cover275⟩,⟨276,witnesses276,cover276⟩,⟨277,witnesses277,cover277⟩,⟨278,witnesses278,cover278⟩,⟨279,witnesses279,cover279⟩,⟨280,witnesses280,cover280⟩,⟨281,witnesses281,cover281⟩,⟨282,witnesses282,cover282⟩,⟨283,witnesses283,cover283⟩,⟨284,witnesses284,cover284⟩,⟨285,witnesses285,cover285⟩,⟨286,witnesses286,cover286⟩,⟨287,witnesses287,cover287⟩,⟨288,witnesses288,cover288⟩,⟨289,witnesses289,cover289⟩,⟨290,witnesses290,cover290⟩,⟨291,witnesses291,cover291⟩,⟨292,witnesses292,cover292⟩,⟨293,witnesses293,cover293⟩,⟨294,witnesses294,cover294⟩,⟨295,witnesses295,cover295⟩,⟨296,witnesses296,cover296⟩,⟨297,witnesses297,cover297⟩,⟨298,witnesses298,cover298⟩,⟨299,witnesses299,cover299⟩,⟨300,witnesses300,cover300⟩,⟨301,witnesses301,cover301⟩,⟨302,witnesses302,cover302⟩,⟨303,witnesses303,cover303⟩,⟨304,witnesses304,cover304⟩,⟨305,witnesses305,cover305⟩,⟨306,witnesses306,cover306⟩,⟨307,witnesses307,cover307⟩,⟨308,witnesses308,cover308⟩,⟨309,witnesses309,cover309⟩,⟨310,witnesses310,cover310⟩,⟨311,witnesses311,cover311⟩,⟨312,witnesses312,cover312⟩,⟨313,witnesses313,cover313⟩,⟨314,witnesses314,cover314⟩,⟨315,witnesses315,cover315⟩,⟨316,witnesses316,cover316⟩,⟨317,witnesses317,cover317⟩,⟨318,witnesses318,cover318⟩,⟨319,witnesses319,cover319⟩,⟨320,witnesses320,cover320⟩,⟨321,witnesses321,cover321⟩,⟨322,witnesses322,cover322⟩,⟨323,witnesses323,cover323⟩,⟨324,witnesses324,cover324⟩,⟨325,witnesses325,cover325⟩,⟨326,witnesses326,cover326⟩,⟨327,witnesses327,cover327⟩,⟨328,witnesses328,cover328⟩,⟨329,witnesses329,cover329⟩,⟨330,witnesses330,cover330⟩,⟨331,witnesses331,cover331⟩,⟨332,witnesses332,cover332⟩,⟨333,witnesses333,cover333⟩,⟨334,witnesses334,cover334⟩,⟨335,witnesses335,cover335⟩,⟨336,witnesses336,cover336⟩,⟨337,witnesses337,cover337⟩,⟨338,witnesses338,cover338⟩,⟨339,witnesses339,cover339⟩,⟨340,witnesses340,cover340⟩,⟨341,witnesses341,cover341⟩,⟨342,witnesses342,cover342⟩,⟨343,witnesses343,cover343⟩,⟨344,witnesses344,cover344⟩,⟨345,witnesses345,cover345⟩]
theorem every_residual (d e i : Nat) (dp : 0<d) (de : d≤e) (en : e≤345)
    (hit : CutHits (cuts d e) i) : ResidualCertificate S base.vertexBoxes (0,d) (normalizedOther 691 d e i) := by
  have ix : d∈List.range' 1 345 := List.mem_range'.mpr ⟨d-1,by omega,by omega⟩
  have all : checkedResid.map CheckedResid.d=List.range' 1 345 := rfl
  rw [←all] at ix
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ix
  have mem := admitted_mem de en hit
  rw [←w.covered] at mem
  obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
  have E := congrArg Prod.fst eq
  have I := congrArg Prod.snd eq
  change r.e=e at E
  change r.i=i at I
  simpa only [E,I] using r.cert
def checkedOrder : GeneralOddShell.QuarterGapPilot.QuarterOddOrderCertificate 691 where
  root := base
  odd := by decide
  large := by decide
  ordered := fun j h=>of_decide_eq_true (List.all_eq_true.mp phaseOrderCheck j (List.mem_range.mpr h))
  above := fun j h hn=>of_decide_eq_true (List.all_eq_true.mp phaseAboveCheck j (List.mem_range'.mpr ⟨j-1,by omega,by omega⟩))
  c3 := c3Check
  cuts := cuts
  cutsOK := cutOK
  residual := fun d e i dp de en _ => every_residual d e i dp de en
theorem order691_no_digon : ∃ P : A359AllOrder.Polygon 691, ∀ w,A359AllOrder.away P.carriers w→¬A359AllOrder.twoBoundaryEdges (A359AllOrder.regularBoundary P.carriers P.marks w) := checkedOrder.no_digon
#print axioms order691_no_digon

end GeneralOddShell.Order691
