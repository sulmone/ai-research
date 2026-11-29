import Model
open Model

open Ledger
namespace CoverBinary
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def c : Q := (3886273 / 2000000)
def ceiling : Q := (499999987587 / 500000000000)
def cut : Q := (6582810340004077634877 / 4722366482869645213696)
theorem cutBracket :
    (0 : Q) < (cut : Q) ∧
    ((cut ^ 2) : Q) ≤ ((3886273 / 2000000) : Q) ∧
    ((3886273 / 2000000) : Q) < (((cut + (1 / 4722366482869645213696)) ^ 2) : Q) := by decide +kernel

def s : Q := (581843728835225729475 / 295147905179352825856)
theorem sBracket :
    (0 : Q) < (s : Q) ∧
    ((s ^ 2) : Q) ≤ ((3886273 / 1000000) : Q) ∧
    ((3886273 / 1000000) : Q) < (((s + (1 / 4722366482869645213696)) ^ 2) : Q) := by decide +kernel

def cutoffOne : Q := (((9 * c) * (((c ^ 2) / 2) - ((4 * cut) / 3))) / 2)
theorem unchangedCutoff :
    (cutoffOne : Q) < (1 : Q) ∧
    ((up (cutoffOne * (10 ^ 12))) : Q) = (255945887190 : Q) ∧
    (ceiling : Q) < (1 : Q) := by decide +kernel

def ul : Q := (81794269814551465751 / 2361183241434822606848)
def uh : Q := (163588539629102931503 / 4722366482869645213696)
theorem polynomialBranch :
    (((((9 / 4) * (c ^ 3)) * uh) * ((1 + uh) ^ 2)) : Q) < (1 : Q) ∧
    ((uh - ul) : Q) = ((1 / (2 ^ 72)) : Q) := by decide +kernel

def edge00 : Q := 0
def edge01 : Q := (3886273 / 8000000)
theorem interval01 :
    (edge00 : Q) < (edge01 : Q) := by decide +kernel

theorem area01 :
    9*(vertexProduct edge00 edge01 c)^2 ≤ 4*c := by decide +kernel

theorem piece01 : Covered c s ceiling edge00 edge01 := single (area_cell area01)
def edge02 : Q := (11658819 / 16000000)
theorem interval02 :
    (edge01 : Q) < (edge02 : Q) := by decide +kernel

theorem area02 :
    9*(vertexProduct edge01 edge02 c)^2 ≤ 4*c := by decide +kernel

theorem piece02 : Covered c s ceiling edge01 edge02 := single (area_cell area02)
def edge03 : Q := (27203911 / 32000000)
theorem interval03 :
    (edge02 : Q) < (edge03 : Q) := by decide +kernel

theorem area03 :
    9*(vertexProduct edge02 edge03 c)^2 ≤ 4*c := by decide +kernel

theorem piece03 : Covered c s ceiling edge02 edge03 := single (area_cell area03)
def edge04 : Q := (2786457741 / 3276800000)
theorem interval04 :
    (edge03 : Q) < (edge04 : Q) := by decide +kernel

theorem area04 :
    9*(vertexProduct edge03 edge04 c)^2 ≤ 4*c := by decide +kernel

theorem piece04 : Covered c s ceiling edge03 edge04 := single (area_cell area04)
def edge05 : Q := (27868463683 / 32768000000)
theorem interval05 :
    (edge04 : Q) < (edge05 : Q) := by decide +kernel

theorem area05 :
    9*(vertexProduct edge04 edge05 c)^2 ≤ 4*c := by decide +kernel

theorem piece05 : Covered c s ceiling edge04 edge05 := single (area_cell area05)
def edge06 : Q := (55740813639 / 65536000000)
theorem interval06 :
    (edge05 : Q) < (edge06 : Q) := by decide +kernel

theorem area06 :
    9*(vertexProduct edge05 edge06 c)^2 ≤ 4*c := by decide +kernel

theorem piece06 : Covered c s ceiling edge05 edge06 := single (area_cell area06)
def edge07 : Q := (111485513551 / 131072000000)
theorem interval07 :
    (edge06 : Q) < (edge07 : Q) := by decide +kernel

theorem area07 :
    9*(vertexProduct edge06 edge07 c)^2 ≤ 4*c := by decide +kernel

theorem piece07 : Covered c s ceiling edge06 edge07 := single (area_cell area07)
def edge08 : Q := (1783799307 / 2097152000)
theorem interval08 :
    (edge07 : Q) < (edge08 : Q) := by decide +kernel

theorem area08 :
    9*(vertexProduct edge07 edge08 c)^2 ≤ 4*c := by decide +kernel

theorem piece08 : Covered c s ceiling edge07 edge08 := single (area_cell area08)
def edge09 : Q := (445953713023 / 524288000000)
theorem interval09 :
    (edge08 : Q) < (edge09 : Q) := by decide +kernel

theorem area09 :
    9*(vertexProduct edge08 edge09 c)^2 ≤ 4*c := by decide +kernel

theorem piece09 : Covered c s ceiling edge08 edge09 := single (area_cell area09)
def edge10 : Q := (356763747673 / 419430400000)
theorem interval10 :
    (edge09 : Q) < (edge10 : Q) := by decide +kernel

theorem area10 :
    9*(vertexProduct edge09 edge10 c)^2 ≤ 4*c := by decide +kernel

theorem piece10 : Covered c s ceiling edge09 edge10 := single (area_cell area10)
def edge11 : Q := (7135278839733 / 8388608000000)
theorem interval11 :
    (edge10 : Q) < (edge11 : Q) := by decide +kernel

theorem area11 :
    9*(vertexProduct edge10 edge11 c)^2 ≤ 4*c := by decide +kernel

theorem piece11 : Covered c s ceiling edge10 edge11 := single (area_cell area11)
def edge12 : Q := (5708223849041 / 6710886400000)
theorem interval12 :
    (edge11 : Q) < (edge12 : Q) := by decide +kernel

theorem area12 :
    9*(vertexProduct edge11 edge12 c)^2 ≤ 4*c := by decide +kernel

theorem piece12 : Covered c s ceiling edge11 edge12 := single (area_cell area12)
def edge13 : Q := (14270561565739 / 16777216000000)
theorem interval13 :
    (edge12 : Q) < (edge13 : Q) := by decide +kernel

def xl13 : Q := (3726210333543378936253 / 4722366482869645213696)
def xh13 : Q := (1863105166771689468127 / 2361183241434822606848)
def yl13 : Q := (4871044126759083335291 / 4722366482869645213696)
def yh13 : Q := (1217761031689770833823 / 1180591620717411303424)
theorem bounds13 :
    Universal c s ceiling edge12 edge13 ul uh xl13 xh13 yl13 yh13 := by decide +kernel

def upper13 : Q := (40685349342220016771583056563450924701445156190444876506837587259325177592505040159136676420487608324013999258422619025072157470956885660642817619381 / 40685350352295092545245605078549174515239144127733762018177374554954846482666649093413657916351929124428955663512155737810717351811535079937411121152)
theorem exactBound13 :
    universalQ c ul xh13 yh13 = upper13 ∧
    upper13 ≤ ceiling := by decide +kernel

theorem grids13 :
    ((xh13 - xl13) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh13 - yl13) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece13 : Covered c s ceiling edge12 edge13 := single (universal_cell bounds13)
def edge14 : Q := (3567641363003 / 4194304000000)
theorem interval14 :
    (edge13 : Q) < (edge14 : Q) := by decide +kernel

def xl14 : Q := (931552679293135073959 / 1180591620717411303424)
def xh14 : Q := (3726210717172540295837 / 4722366482869645213696)
def yl14 : Q := (1217760928179831863951 / 1180591620717411303424)
def yh14 : Q := (4871043712719327455805 / 4722366482869645213696)
theorem bounds14 :
    Universal c s ceiling edge13 edge14 ul uh xl14 xh14 yl14 yh14 := by decide +kernel

def upper14 : Q := (325482716754661096397570187864451214721659849900907805876882333581296123270906493069425450614091167592763911726163881982848142040706762270291309830679 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound14 :
    universalQ c ul xh14 yh14 = upper14 ∧
    upper14 ≤ ceiling := by decide +kernel

theorem grids14 :
    ((xh14 - xl14) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh14 - yl14) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece14 : Covered c s ceiling edge13 edge14 := single (universal_cell bounds14)
def edge15 : Q := (891911312319 / 1048576000000)
theorem interval15 :
    (edge14 : Q) < (edge15 : Q) := by decide +kernel

def xl15 : Q := (3726212251681445223369 / 4722366482869645213696)
def xh15 : Q := (1863106125840722611685 / 2361183241434822606848)
def yl15 : Q := (152220093296210238743 / 147573952589676412928)
def yh15 : Q := (4871042985478727639777 / 4722366482869645213696)
theorem bounds15 :
    Universal c s ceiling edge14 edge15 ul uh xl15 xh15 yl15 yh15 := by decide +kernel

def upper15 : Q := (40685323243060261875160725903053048957396502500101828930709327260715691410875133143968100767768777443004138765833730094090399839258625125748556332767 / 40685350352295092545245605078549174515239144127733762018177374554954846482666649093413657916351929124428955663512155737810717351811535079937411121152)
theorem exactBound15 :
    universalQ c ul xh15 yh15 = upper15 ∧
    upper15 ≤ ceiling := by decide +kernel

theorem grids15 :
    ((xh15 - xl15) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh15 - yl15) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece15 : Covered c s ceiling edge14 edge15 := single (universal_cell bounds15)
def edge16 : Q := (6968087489 / 8192000000)
theorem interval16 :
    (edge15 : Q) < (edge16 : Q) := by decide +kernel

def xl16 : Q := (465777298699152128557 / 590295810358705651712)
def xh16 : Q := (3726218389593217028457 / 4722366482869645213696)
def yl16 : Q := (4871040076495425517941 / 4722366482869645213696)
def yh16 : Q := (2435520038247712758971 / 2361183241434822606848)
theorem bounds16 :
    Universal c s ceiling edge15 edge16 ul uh xl16 xh16 yl16 yh16 := by decide +kernel

def upper16 : Q := (325482062699317460699854589822667748245793026807901873575589950005129562193348869878397058663472917817427071050685153392018456288753761974654708726995 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound16 :
    universalQ c ul xh16 yh16 = upper16 ∧
    upper16 ≤ ceiling := by decide +kernel

theorem grids16 :
    ((xh16 - xl16) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh16 - yl16) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece16 : Covered c s ceiling edge15 edge16 := single (universal_cell bounds16)
def edge17 : Q := (11149717237 / 13107200000)
theorem interval17 :
    (edge16 : Q) < (edge17 : Q) := by decide +kernel

def xl17 : Q := (3726316569233027408373 / 4722366482869645213696)
def xh17 : Q := (1863158284616513704187 / 2361183241434822606848)
def yl17 : Q := (4871038116822912075873 / 4722366482869645213696)
def yh17 : Q := (2435519058411456037937 / 2361183241434822606848)
theorem bounds17 :
    Universal c s ceiling edge16 edge17 ul uh xl17 xh17 yl17 yh17 := by decide +kernel

def upper17 : Q := (40685297959731514662168278535873570959397375639506154192583602368421402895759327746850036326043398411546468716191009343097340089921862283696119605505 / 40685350352295092545245605078549174515239144127733762018177374554954846482666649093413657916351929124428955663512155737810717351811535079937411121152)
theorem exactBound17 :
    universalQ c ul xh17 yh17 = upper17 ∧
    upper17 ≤ ceiling := by decide +kernel

theorem grids17 :
    ((xh17 - xl17) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh17 - yl17) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece17 : Covered c s ceiling edge16 edge17 := single (universal_cell bounds17)
def edge18 : Q := (27876236229 / 32768000000)
theorem interval18 :
    (edge17 : Q) < (edge18 : Q) := by decide +kernel

def xl18 : Q := (3726414698148933261599 / 4722366482869645213696)
def xh18 : Q := (116450459317154164425 / 147573952589676412928)
def yl18 : Q := (4870813203363364080745 / 4722366482869645213696)
def yh18 : Q := (2435406601681682040373 / 2361183241434822606848)
theorem bounds18 :
    Universal c s ceiling edge17 edge18 ul uh xl18 xh18 yl18 yh18 := by decide +kernel

def upper18 : Q := (9931617264302786142179960509938819834861715466754489783677408000050333572142559670578669104183530822277941166305877416513918311599433463093879859 / 9932946863353294078429102802380169559384556671810000492719085584705773067057287376321693827234357696393788003787147396926444665969613056625344512)
theorem exactBound18 :
    universalQ c ul xh18 yh18 = upper18 ∧
    upper18 ≤ ceiling := by decide +kernel

theorem grids18 :
    ((xh18 - xl18) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh18 - yl18) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece18 : Covered c s ceiling edge17 edge18 := single (universal_cell bounds18)
def edge19 : Q := (13940061251 / 16384000000)
theorem interval19 :
    (edge18 : Q) < (edge19 : Q) := by decide +kernel

def xl19 : Q := (3726610803825057226345 / 4722366482869645213696)
def xh19 : Q := (1863305401912528613173 / 2361183241434822606848)
def yl19 : Q := (304412572045068330869 / 295147905179352825856)
def yh19 : Q := (4870601152721093293905 / 4722366482869645213696)
theorem bounds19 :
    Universal c s ceiling edge18 edge19 ul uh xl19 xh19 yl19 yh19 := by decide +kernel

def upper19 : Q := (40674912341479289513812824932848444838793867049218463853083179846833218735344055015499579755509644858899544373387236171445135026611119693274322682031 / 40685350352295092545245605078549174515239144127733762018177374554954846482666649093413657916351929124428955663512155737810717351811535079937411121152)
theorem exactBound19 :
    universalQ c ul xh19 yh19 = upper19 ∧
    upper19 ≤ ceiling := by decide +kernel

theorem grids19 :
    ((xh19 - xl19) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh19 - yl19) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece19 : Covered c s ceiling edge18 edge19 := single (universal_cell bounds19)
def edge20 : Q := (3485986881 / 4096000000)
theorem interval20 :
    (edge19 : Q) < (edge20 : Q) := by decide +kernel

def xl20 : Q := (3727002406666595505671 / 4722366482869645213696)
def xh20 : Q := (465875300833324438209 / 590295810358705651712)
def yl20 : Q := (4870176930807284419407 / 4722366482869645213696)
def yh20 : Q := (304386058175455276213 / 295147905179352825856)
theorem bounds20 :
    Universal c s ceiling edge19 edge20 ul uh xl20 xh20 yl20 yh20 := by decide +kernel

def upper20 : Q := (635389473696262612244680975077542278559201554420357840381195534660893761155127611032777951606590379753250257026241470963908195178239345736071170539 / 635708599254610821019462579352330851800611626995840031534021477421169476291666392084588404942998892569202432242377433403292458622055235624022048768)
theorem exactBound20 :
    universalQ c ul xh20 yh20 = upper20 ∧
    upper20 ≤ ceiling := by decide +kernel

theorem grids20 :
    ((xh20 - xl20) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh20 - yl20) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece20 : Covered c s ceiling edge19 edge20 := single (universal_cell bounds20)
def edge21 : Q := (1744936577 / 2048000000)
theorem interval21 :
    (edge20 : Q) < (edge21 : Q) := by decide +kernel

def xl21 : Q := (3728560709234900152559 / 4722366482869645213696)
def xh21 : Q := (233035044327181259535 / 295147905179352825856)
def yl21 : Q := (1217357489087031711775 / 1180591620717411303424)
def yh21 : Q := (4869429956348126847101 / 4722366482869645213696)
theorem bounds21 :
    Universal c s ceiling edge20 edge21 ul uh xl21 xh21 yl21 yh21 := by decide +kernel

def upper21 : Q := (79390870736904035045061608694907448647351432633262014142908858993820219984504009298754878652649823008938244190703962826108674199134607239848309477 / 79463574906826352627432822419041356475076453374480003941752684677646184536458299010573550617874861571150304030297179175411557327756904453002756096)
theorem exactBound21 :
    universalQ c ul xh21 yh21 = upper21 ∧
    upper21 ≤ ceiling := by decide +kernel

theorem grids21 :
    ((xh21 - xl21) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh21 - yl21) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece21 : Covered c s ceiling edge20 edge21 := single (universal_cell bounds21)
def edge22 : Q := (34976457 / 40960000)
theorem interval22 :
    (edge21 : Q) < (edge22 : Q) := by decide +kernel

def xl22 : Q := (3731638444773668590063 / 4722366482869645213696)
def xh22 : Q := (233227402798354286879 / 295147905179352825856)
def yl22 : Q := (4866025752139357776361 / 4722366482869645213696)
def yh22 : Q := (2433012876069678888181 / 2361183241434822606848)
theorem bounds22 :
    Universal c s ceiling edge21 edge22 ul uh xl22 xh22 yl22 yh22 := by decide +kernel

def upper22 : Q := (79234432948863640004556089172056295787317412319319376714492731896060264832666432985107456983371012070886120727729709504051754796205718410615238133 / 79463574906826352627432822419041356475076453374480003941752684677646184536458299010573550617874861571150304030297179175411557327756904453002756096)
theorem exactBound22 :
    universalQ c ul xh22 yh22 = upper22 ∧
    upper22 ≤ ceiling := by decide +kernel

theorem grids22 :
    ((xh22 - xl22) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh22 - yl22) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece22 : Covered c s ceiling edge21 edge22 := single (universal_cell bounds22)
def edge23 : Q := (439148849 / 512000000)
theorem interval23 :
    (edge22 : Q) < (edge23 : Q) := by decide +kernel

def xl23 : Q := (3737638882727303405103 / 4722366482869645213696)
def xh23 : Q := (233602430170456462819 / 295147905179352825856)
def yl23 : Q := (1214796771325422054363 / 1180591620717411303424)
def yh23 : Q := (4859187085301688217453 / 4722366482869645213696)
theorem bounds23 :
    Universal c s ceiling edge22 edge23 ul uh xl23 xh23 yl23 yh23 := by decide +kernel

def upper23 : Q := (78920556621567847645818594172199293535196855900138926680568893272923335058907063389449106247925864797694446673384489387129603997615057798721921641 / 79463574906826352627432822419041356475076453374480003941752684677646184536458299010573550617874861571150304030297179175411557327756904453002756096)
theorem exactBound23 :
    universalQ c ul xh23 yh23 = upper23 ∧
    upper23 ≤ ceiling := by decide +kernel

theorem grids23 :
    ((xh23 - xl23) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh23 - yl23) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece23 : Covered c s ceiling edge22 edge23 := single (universal_cell bounds23)
def edge24 : Q := (221517561 / 256000000)
theorem interval24 :
    (edge23 : Q) < (edge24 : Q) := by decide +kernel

def xl24 : Q := (1874511527581739811745 / 2361183241434822606848)
def xh24 : Q := (3749023055163479623491 / 4722366482869645213696)
def yl24 : Q := (4845391662411389905449 / 4722366482869645213696)
def yh24 : Q := (2422695831205694952725 / 2361183241434822606848)
theorem bounds24 :
    Universal c s ceiling edge23 edge24 ul uh xl24 xh24 yl24 yh24 := by decide +kernel

def upper24 : Q := (320671686275213985858170539551828170932984934648233314088975698514865837524276670875328198746855914498780199257864576971340886732945953097793625559753 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound24 :
    universalQ c ul xh24 yh24 = upper24 ∧
    upper24 ≤ ceiling := by decide +kernel

theorem grids24 :
    ((xh24 - xl24) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh24 - yl24) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece24 : Covered c s ceiling edge23 edge24 := single (universal_cell bounds24)
def edge25 : Q := (112701917 / 128000000)
theorem interval25 :
    (edge24 : Q) < (edge25 : Q) := by decide +kernel

def xl25 : Q := (471168744481539544483 / 590295810358705651712)
def xh25 : Q := (3769349955852316355865 / 4722366482869645213696)
def yl25 : Q := (2408675276304705560119 / 2361183241434822606848)
def yh25 : Q := (4817350552609411120239 / 4722366482869645213696)
theorem bounds25 :
    Universal c s ceiling edge24 edge25 ul uh xl25 xh25 yl25 yh25 := by decide +kernel

def upper25 : Q := (315441010020693085932551814313591509688690864462248043851065217672249287880976560155745607881040456991417682826799663021195847778394366582370729352323 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound25 :
    universalQ c ul xh25 yh25 = upper25 ∧
    upper25 ≤ ceiling := by decide +kernel

theorem grids25 :
    ((xh25 - xl25) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh25 - yl25) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece25 : Covered c s ceiling edge24 edge25 := single (universal_cell bounds25)
def edge26 : Q := (11658819 / 12800000)
theorem interval26 :
    (edge25 : Q) < (edge26 : Q) := by decide +kernel

def xl26 : Q := (950102455499034031607 / 1180591620717411303424)
def xh26 : Q := (3800409821996136126429 / 4722366482869645213696)
def yl26 : Q := (2379811524696537127429 / 2361183241434822606848)
def yh26 : Q := (4759623049393074254859 / 4722366482869645213696)
theorem bounds26 :
    Universal c s ceiling edge25 edge26 ul uh xl26 xh26 yl26 yh26 := by decide +kernel

def upper26 : Q := (304792846706966909348753031295040705234819651480336033758596894094353251128007964441797285594649413670319549603797167548017472904873994039285388286295 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound26 :
    universalQ c ul xh26 yh26 = upper26 ∧
    upper26 ≤ ceiling := by decide +kernel

theorem grids26 :
    ((xh26 - xl26) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh26 - yl26) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece26 : Covered c s ceiling edge25 edge26 := single (universal_cell bounds26)
def edge27 : Q := (3886273 / 4000000)
theorem interval27 :
    (edge26 : Q) < (edge27 : Q) := by decide +kernel

def xl27 : Q := (478134516171269560963 / 590295810358705651712)
def xh27 : Q := (3825076129370156487705 / 4722366482869645213696)
def yl27 : Q := (4638558531468249230703 / 4722366482869645213696)
def yh27 : Q := (289909908216765576919 / 295147905179352825856)
theorem bounds27 :
    Universal c s ceiling edge26 edge27 ul uh xl27 xh27 yl27 yh27 := by decide +kernel

def upper27 : Q := (283008356038622285138898137645851355257939705800253145391707163606340268027729510900453358063673643775351991482651173180957424307097537660710857151363 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound27 :
    universalQ c ul xh27 yh27 = upper27 ∧
    upper27 ≤ ceiling := by decide +kernel

theorem grids27 :
    ((xh27 - xl27) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh27 - yl27) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece27 : Covered c s ceiling edge26 edge27 := single (universal_cell bounds27)
def edge28 : Q := c
theorem interval28 :
    (edge27 : Q) < (edge28 : Q) := by decide +kernel

def xl28 : Q := (478134516171269560963 / 590295810358705651712)
def xh28 : Q := (3825076129370156487705 / 4722366482869645213696)
def yl28 : Q := (1097013891905124095581 / 1180591620717411303424)
def yh28 : Q := (4388055567620496382325 / 4722366482869645213696)
theorem bounds28 :
    Universal c s ceiling edge27 edge28 ul uh xl28 xh28 yl28 yh28 := by decide +kernel

def upper28 : Q := (241064900791817571240695952760727417407713508940821077998766474098063658425709429533806491752540940389463162559376783062871947994224272330632361087875 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound28 :
    universalQ c ul xh28 yh28 = upper28 ∧
    upper28 ≤ ceiling := by decide +kernel

theorem grids28 :
    ((xh28 - xl28) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh28 - yl28) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece28 : Covered c s ceiling edge27 edge28 := single (universal_cell bounds28)
theorem roundedWorst :
    (upper13 : Q) ≤ (upper13 : Q) ∧
    (upper14 : Q) ≤ (upper13 : Q) ∧
    (upper15 : Q) ≤ (upper13 : Q) ∧
    (upper16 : Q) ≤ (upper13 : Q) ∧
    (upper17 : Q) ≤ (upper13 : Q) ∧
    (upper18 : Q) ≤ (upper13 : Q) ∧
    (upper19 : Q) ≤ (upper13 : Q) ∧
    (upper20 : Q) ≤ (upper13 : Q) ∧
    (upper21 : Q) ≤ (upper13 : Q) ∧
    (upper22 : Q) ≤ (upper13 : Q) ∧
    (upper23 : Q) ≤ (upper13 : Q) ∧
    (upper24 : Q) ≤ (upper13 : Q) ∧
    (upper25 : Q) ≤ (upper13 : Q) ∧
    (upper26 : Q) ≤ (upper13 : Q) ∧
    (upper27 : Q) ≤ (upper13 : Q) ∧
    (upper28 : Q) ≤ (upper13 : Q) ∧
    ((ceiling - (1 / (10 ^ 12))) : Q) < (upper13 : Q) ∧
    (upper13 : Q) ≤ (ceiling : Q) ∧
    ((up (upper13 * (10 ^ 12))) : Q) = (999999975174 : Q) := by decide +kernel

theorem fullCover : Covered c s ceiling 0 c := by
  simpa only [edge00, edge28, Rat.cast_zero] using (join (join (join (join piece01 (join piece02 piece03)) (join (join piece04 piece05) (join piece06 piece07))) (join (join piece08 (join piece09 piece10)) (join (join piece11 piece12) (join piece13 piece14)))) (join (join (join piece15 (join piece16 piece17)) (join (join piece18 piece19) (join piece20 piece21))) (join (join piece22 (join piece23 piece24)) (join (join piece25 piece26) (join piece27 piece28)))))
theorem finiteExclusion : Excludes c s ∧ 9*(c:ℝ)*((c:ℝ)^2/2-4*Real.sqrt c/3)/2 < 1 := by
  constructor
  · apply excludes_of_cover _ _ fullCover
    · have h := sqrt_lower (c := 2*c) (s := s) (by decide +kernel) (by decide +kernel)
      simpa only [Rat.cast_mul, Rat.cast_ofNat] using h
    · exact_mod_cast unchangedCutoff.2.2
  · exact one_cutoff (s := cut) (by decide +kernel) (by decide +kernel) unchangedCutoff.1
#print axioms cutBracket
#print axioms sBracket
#print axioms unchangedCutoff
#print axioms polynomialBranch
#print axioms interval01
#print axioms area01
#print axioms piece01
#print axioms interval02
#print axioms area02
#print axioms piece02
#print axioms interval03
#print axioms area03
#print axioms piece03
#print axioms interval04
#print axioms area04
#print axioms piece04
#print axioms interval05
#print axioms area05
#print axioms piece05
#print axioms interval06
#print axioms area06
#print axioms piece06
#print axioms interval07
#print axioms area07
#print axioms piece07
#print axioms interval08
#print axioms area08
#print axioms piece08
#print axioms interval09
#print axioms area09
#print axioms piece09
#print axioms interval10
#print axioms area10
#print axioms piece10
#print axioms interval11
#print axioms area11
#print axioms piece11
#print axioms interval12
#print axioms area12
#print axioms piece12
#print axioms interval13
#print axioms bounds13
#print axioms exactBound13
#print axioms grids13
#print axioms piece13
#print axioms interval14
#print axioms bounds14
#print axioms exactBound14
#print axioms grids14
#print axioms piece14
#print axioms interval15
#print axioms bounds15
#print axioms exactBound15
#print axioms grids15
#print axioms piece15
#print axioms interval16
#print axioms bounds16
#print axioms exactBound16
#print axioms grids16
#print axioms piece16
#print axioms interval17
#print axioms bounds17
#print axioms exactBound17
#print axioms grids17
#print axioms piece17
#print axioms interval18
#print axioms bounds18
#print axioms exactBound18
#print axioms grids18
#print axioms piece18
#print axioms interval19
#print axioms bounds19
#print axioms exactBound19
#print axioms grids19
#print axioms piece19
#print axioms interval20
#print axioms bounds20
#print axioms exactBound20
#print axioms grids20
#print axioms piece20
#print axioms interval21
#print axioms bounds21
#print axioms exactBound21
#print axioms grids21
#print axioms piece21
#print axioms interval22
#print axioms bounds22
#print axioms exactBound22
#print axioms grids22
#print axioms piece22
#print axioms interval23
#print axioms bounds23
#print axioms exactBound23
#print axioms grids23
#print axioms piece23
#print axioms interval24
#print axioms bounds24
#print axioms exactBound24
#print axioms grids24
#print axioms piece24
#print axioms interval25
#print axioms bounds25
#print axioms exactBound25
#print axioms grids25
#print axioms piece25
#print axioms interval26
#print axioms bounds26
#print axioms exactBound26
#print axioms grids26
#print axioms piece26
#print axioms interval27
#print axioms bounds27
#print axioms exactBound27
#print axioms grids27
#print axioms piece27
#print axioms interval28
#print axioms bounds28
#print axioms exactBound28
#print axioms grids28
#print axioms piece28
#print axioms roundedWorst
#print axioms fullCover
#print axioms finiteExclusion
end CoverBinary
