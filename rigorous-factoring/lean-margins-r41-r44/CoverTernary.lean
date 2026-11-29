import Model
open Model

open Ledger
namespace CoverTernary
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def c : Q := (3886273 / 2000000)
def ceiling : Q := (999999818287 / 1000000000000)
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
def edge01 : Q := (3886273 / 6000000)
theorem interval01 :
    (edge00 : Q) < (edge01 : Q) := by decide +kernel

theorem area01 :
    9*(vertexProduct edge00 edge01 c)^2 ≤ 4*c := by decide +kernel

theorem piece01 : Covered c s ceiling edge00 edge01 := single (area_cell area01)
def edge02 : Q := (3886273 / 5400000)
theorem interval02 :
    (edge01 : Q) < (edge02 : Q) := by decide +kernel

theorem area02 :
    9*(vertexProduct edge01 edge02 c)^2 ≤ 4*c := by decide +kernel

theorem piece02 : Covered c s ceiling edge01 edge02 := single (area_cell area02)
def edge03 : Q := (42749003 / 54000000)
theorem interval03 :
    (edge02 : Q) < (edge03 : Q) := by decide +kernel

theorem area03 :
    9*(vertexProduct edge02 edge03 c)^2 ≤ 4*c := by decide +kernel

theorem piece03 : Covered c s ceiling edge02 edge03 := single (area_cell area03)
def edge04 : Q := (66066641 / 81000000)
theorem interval04 :
    (edge03 : Q) < (edge04 : Q) := by decide +kernel

theorem area04 :
    9*(vertexProduct edge03 edge04 c)^2 ≤ 4*c := by decide +kernel

theorem piece04 : Covered c s ceiling edge03 edge04 := single (area_cell area04)
def edge05 : Q := (27203911 / 32400000)
theorem interval05 :
    (edge04 : Q) < (edge05 : Q) := by decide +kernel

theorem area05 :
    9*(vertexProduct edge04 edge05 c)^2 ≤ 4*c := by decide +kernel

theorem piece05 : Covered c s ceiling edge04 edge05 := single (area_cell area05)
def edge06 : Q := (205972469 / 243000000)
theorem interval06 :
    (edge05 : Q) < (edge06 : Q) := by decide +kernel

theorem area06 :
    9*(vertexProduct edge05 edge06 c)^2 ≤ 4*c := by decide +kernel

theorem piece06 : Covered c s ceiling edge05 edge06 := single (area_cell area06)
def edge07 : Q := (1239721087 / 1458000000)
theorem interval07 :
    (edge06 : Q) < (edge07 : Q) := by decide +kernel

theorem area07 :
    9*(vertexProduct edge06 edge07 c)^2 ≤ 4*c := by decide +kernel

theorem piece07 : Covered c s ceiling edge06 edge07 := single (area_cell area07)
def edge08 : Q := (1395172007 / 1640250000)
theorem interval08 :
    (edge07 : Q) < (edge08 : Q) := by decide +kernel

theorem area08 :
    9*(vertexProduct edge07 edge08 c)^2 ≤ 4*c := by decide +kernel

theorem piece08 : Covered c s ceiling edge07 edge08 := single (area_cell area08)
def edge09 : Q := (904075346809 / 1062882000000)
theorem interval09 :
    (edge08 : Q) < (edge09 : Q) := by decide +kernel

theorem area09 :
    9*(vertexProduct edge08 edge09 c)^2 ≤ 4*c := by decide +kernel

theorem piece09 : Covered c s ceiling edge08 edge09 := single (area_cell area09)
def edge10 : Q := (27122299267 / 31886460000)
theorem interval10 :
    (edge09 : Q) < (edge10 : Q) := by decide +kernel

theorem area10 :
    9*(vertexProduct edge09 edge10 c)^2 ≤ 4*c := by decide +kernel

theorem piece10 : Covered c s ceiling edge09 edge10 := single (area_cell area10)
def edge11 : Q := (2712233812973 / 3188646000000)
theorem interval11 :
    (edge10 : Q) < (edge11 : Q) := by decide +kernel

theorem area11 :
    9*(vertexProduct edge10 edge11 c)^2 ≤ 4*c := by decide +kernel

theorem piece11 : Covered c s ceiling edge10 edge11 := single (area_cell area11)
def edge12 : Q := (1017088165649 / 1195742250000)
theorem interval12 :
    (edge11 : Q) < (edge12 : Q) := by decide +kernel

theorem area12 :
    9*(vertexProduct edge11 edge12 c)^2 ≤ 4*c := by decide +kernel

theorem piece12 : Covered c s ceiling edge11 edge12 := single (area_cell area12)
def edge13 : Q := (24410119861849 / 28697814000000)
theorem interval13 :
    (edge12 : Q) < (edge13 : Q) := by decide +kernel

theorem area13 :
    9*(vertexProduct edge12 edge13 c)^2 ≤ 4*c := by decide +kernel

theorem piece13 : Covered c s ceiling edge12 edge13 := single (area_cell area13)
def edge14 : Q := (3661518173591 / 4304672100000)
theorem interval14 :
    (edge13 : Q) < (edge14 : Q) := by decide +kernel

theorem area14 :
    9*(vertexProduct edge13 edge14 c)^2 ≤ 4*c := by decide +kernel

theorem piece14 : Covered c s ceiling edge13 edge14 := single (area_cell area14)
def edge15 : Q := (73230367358093 / 86093442000000)
theorem interval15 :
    (edge14 : Q) < (edge15 : Q) := by decide +kernel

theorem area15 :
    9*(vertexProduct edge14 edge15 c)^2 ≤ 4*c := by decide +kernel

theorem piece15 : Covered c s ceiling edge14 edge15 := single (area_cell area15)
def edge16 : Q := (12205061874061 / 14348907000000)
theorem interval16 :
    (edge15 : Q) < (edge16 : Q) := by decide +kernel

def xl16 : Q := (465776290497534514639 / 590295810358705651712)
def xh16 : Q := (3726210323980276117113 / 4722366482869645213696)
def yl16 : Q := (4871043865219026025763 / 4722366482869645213696)
def yh16 : Q := (1217760966304756506441 / 1180591620717411303424)
theorem bounds16 :
    Universal c s ceiling edge15 edge16 ul uh xl16 xh16 yl16 yh16 := by decide +kernel

def upper16 : Q := (325482743673713410251062620172560796217743308359424722684571316641487950194977901553306855978735623079936416983064005025025745481798842108970245147619 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound16 :
    universalQ c ul xh16 yh16 = upper16 ∧
    upper16 ≤ ceiling := by decide +kernel

theorem grids16 :
    ((xh16 - xl16) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh16 - yl16) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece16 : Covered c s ceiling edge15 edge16 := single (universal_cell bounds16)
def edge17 : Q := (1627341842293 / 1913187600000)
theorem interval17 :
    (edge16 : Q) < (edge17 : Q) := by decide +kernel

def xl17 : Q := (465776318532040578967 / 590295810358705651712)
def xh17 : Q := (3726210548256324631737 / 4722366482869645213696)
def yl17 : Q := (2435521856837432442091 / 2361183241434822606848)
def yh17 : Q := (4871043713674864884183 / 4722366482869645213696)
theorem bounds17 :
    Universal c s ceiling edge16 edge17 ul uh xl17 xh17 yl17 yh17 := by decide +kernel

def upper17 : Q := (325482715731377420985087652857489609056738187127174813307462065189884910238248292005372944948074782046882141868210633855819172664476843081434650818083 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound17 :
    universalQ c ul xh17 yh17 = upper17 ∧
    upper17 ≤ ceiling := by decide +kernel

theorem grids17 :
    ((xh17 - xl17) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh17 - yl17) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece17 : Covered c s ceiling edge16 edge17 := single (universal_cell bounds17)
def edge18 : Q := (452039616541 / 531441000000)
theorem interval18 :
    (edge17 : Q) < (edge18 : Q) := by decide +kernel

def xl18 : Q := (3726211221082882860423 / 4722366482869645213696)
def xh18 : Q := (465776402635360357553 / 590295810358705651712)
def yl18 : Q := (4871043259042099359109 / 4722366482869645213696)
def yh18 : Q := (2435521629521049679555 / 2361183241434822606848)
theorem bounds18 :
    Universal c s ceiling edge17 edge18 ul uh xl18 xh18 yl18 yh18 := by decide +kernel

def upper18 : Q := (635708265438115768584873154308192032483649086067975517238329614720677041620640782737382398726634056225519055633443586801309439796274506149497480411 / 635708599254610821019462579352330851800611626995840031534021477421169476291666392084588404942998892569202432242377433403292458622055235624022048768)
theorem exactBound18 :
    universalQ c ul xh18 yh18 = upper18 ∧
    upper18 ≤ ceiling := by decide +kernel

theorem grids18 :
    ((xh18 - xl18) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh18 - yl18) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece18 : Covered c s ceiling edge17 edge18 := single (universal_cell bounds18)
def edge19 : Q := (60272207957 / 70858800000)
theorem interval19 :
    (edge18 : Q) < (edge19 : Q) := by decide +kernel

def xl19 : Q := (3726217276414763343461 / 4722366482869645213696)
def xh19 : Q := (1863108638207381671731 / 2361183241434822606848)
def yl19 : Q := (2435521212850769028439 / 2361183241434822606848)
def yh19 : Q := (4871042425701538056879 / 4722366482869645213696)
theorem bounds19 :
    Universal c s ceiling edge18 edge19 ul uh xl19 xh19 yl19 yh19 := by decide +kernel

def upper19 : Q := (40685314097494392536320968524455763678299998487374712283906338904859217212960719631918819341745335913442654481907651519694946660568002322610226011449 / 40685350352295092545245605078549174515239144127733762018177374554954846482666649093413657916351929124428955663512155737810717351811535079937411121152)
theorem exactBound19 :
    universalQ c ul xh19 yh19 = upper19 ∧
    upper19 ≤ ceiling := by decide +kernel

theorem grids19 :
    ((xh19 - xl19) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh19 - yl19) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece19 : Covered c s ceiling edge18 edge19 := single (universal_cell bounds19)
def edge20 : Q := (150682463029 / 177147000000)
theorem interval20 :
    (edge19 : Q) < (edge20 : Q) := by decide +kernel

def xl20 : Q := (1863117720626630955771 / 2361183241434822606848)
def xh20 : Q := (3726235441253261911543 / 4722366482869645213696)
def yl20 : Q := (4871030150361367529025 / 4722366482869645213696)
def yh20 : Q := (2435515075180683764513 / 2361183241434822606848)
theorem bounds20 :
    Universal c s ceiling edge19 edge20 ul uh xl20 xh20 yl20 yh20 := by decide +kernel

def upper20 : Q := (325480249397025482937795183104295222930078251577482456587953868718581462411800613729959353458914708458664636374501106020669838698324600602850479742093 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound20 :
    universalQ c ul xh20 yh20 = upper20 ∧
    upper20 ≤ ceiling := by decide +kernel

theorem grids20 :
    ((xh20 - xl20) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh20 - yl20) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece20 : Covered c s ceiling edge19 edge20 := single (universal_cell bounds20)
def edge21 : Q := (100456270777 / 118098000000)
theorem interval21 :
    (edge20 : Q) < (edge21 : Q) := by decide +kernel

def xl21 : Q := (3726253604356065900807 / 4722366482869645213696)
def xh21 : Q := (465781700544508237601 / 590295810358705651712)
def yl21 : Q := (608873568649741948663 / 590295810358705651712)
def yh21 : Q := (4870988549197935589305 / 4722366482869645213696)
theorem bounds21 :
    Universal c s ceiling edge20 edge21 ul uh xl21 xh21 yl21 yh21 := by decide +kernel

def upper21 : Q := (635688023647005483280200412406949507079957385793064696283745250028883487637805786425350171789348834774221461422091440760731972883027512167056020043 / 635708599254610821019462579352330851800611626995840031534021477421169476291666392084588404942998892569202432242377433403292458622055235624022048768)
theorem exactBound21 :
    universalQ c ul xh21 yh21 = upper21 ∧
    upper21 ≤ ceiling := by decide +kernel

theorem grids21 :
    ((xh21 - xl21) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh21 - yl21) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece21 : Covered c s ceiling edge20 edge21 := single (universal_cell bounds21)
def edge22 : Q := (2009203141 / 2361960000)
theorem interval22 :
    (edge21 : Q) < (edge22 : Q) := by decide +kernel

def xl22 : Q := (3726308083250564191887 / 4722366482869645213696)
def xh22 : Q := (232894255203160261993 / 295147905179352825856)
def yl22 : Q := (608868965025668758597 / 590295810358705651712)
def yh22 : Q := (4870951720205350068777 / 4722366482869645213696)
theorem bounds22 :
    Universal c s ceiling edge21 edge22 ul uh xl22 xh22 yl22 yh22 := by decide +kernel

def upper22 : Q := (79459345086321687475872614201200332750660786250797243271874636709956566388768692122862252796465612483236050576230229259819127277853746006428922067 / 79463574906826352627432822419041356475076453374480003941752684677646184536458299010573550617874861571150304030297179175411557327756904453002756096)
theorem exactBound22 :
    universalQ c ul xh22 yh22 = upper22 ∧
    upper22 ≤ ceiling := by decide +kernel

theorem grids22 :
    ((xh22 - xl22) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh22 - yl22) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece22 : Covered c s ceiling edge21 edge22 := single (universal_cell bounds22)
def edge23 : Q := (33488014441 / 39366000000)
theorem interval23 :
    (edge22 : Q) < (edge23 : Q) := by decide +kernel

def xl23 : Q := (1863181273262362408625 / 2361183241434822606848)
def xh23 : Q := (3726362546524724817251 / 4722366482869645213696)
def yl23 : Q := (608853363799560534899 / 590295810358705651712)
def yh23 : Q := (4870826910396484279193 / 4722366482869645213696)
theorem bounds23 :
    Universal c s ceiling edge22 edge23 ul uh xl23 xh23 yl23 yh23 := by decide +kernel

def upper23 : Q := (325441533404237743769646349248257524106245160339796271367299757874602561921317522945978656611586979861973005400128308684091140941523228183547421775337 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound23 :
    universalQ c ul xh23 yh23 = upper23 ∧
    upper23 ≤ ceiling := by decide +kernel

theorem grids23 :
    ((xh23 - xl23) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh23 - yl23) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece23 : Covered c s ceiling edge22 edge23 := single (universal_cell bounds23)
def edge24 : Q := (16745950357 / 19683000000)
theorem interval24 :
    (edge23 : Q) < (edge24 : Q) := by decide +kernel

def xl24 : Q := (1863262921316014233201 / 2361183241434822606848)
def xh24 : Q := (3726525842632028466403 / 4722366482869645213696)
def yl24 : Q := (1217679099170169825243 / 1180591620717411303424)
def yh24 : Q := (4870716396680679300973 / 4722366482869645213696)
theorem bounds24 :
    Universal c s ceiling edge23 edge24 ul uh xl24 xh24 yl24 yh24 := by decide +kernel

def upper24 : Q := (325421157141707557669919626675408251917538118756258667381858455531970321264178858798411830488167562336318719592995761159939731176414678091765904011625 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound24 :
    universalQ c ul xh24 yh24 = upper24 ∧
    upper24 ≤ ceiling := by decide +kernel

theorem grids24 :
    ((xh24 - xl24) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh24 - yl24) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece24 : Covered c s ceiling edge23 edge24 := single (universal_cell bounds24)
def edge25 : Q := (11165262329 / 13122000000)
theorem interval25 :
    (edge24 : Q) < (edge25 : Q) := by decide +kernel

def xl25 : Q := (3726688998180935158243 / 4722366482869645213696)
def xh25 : Q := (931672249545233789561 / 1180591620717411303424)
def yl25 : Q := (4870341910423161397257 / 4722366482869645213696)
def yh25 : Q := (2435170955211580698629 / 2361183241434822606848)
theorem bounds25 :
    Universal c s ceiling edge24 edge25 ul uh xl25 xh25 yl25 yh25 := by decide +kernel

def upper25 : Q := (5083583174115004874544311746391004459600178416224221786277884834615560421370871926372345421135491062100998048248494138005028708991383604093106638819 / 5085668794036886568155700634818646814404893015966720252272171819369355810333331136676707239543991140553619457939019467226339668976441884992176390144)
theorem exactBound25 :
    universalQ c ul xh25 yh25 = upper25 ∧
    upper25 ≤ ceiling := by decide +kernel

theorem grids25 :
    ((xh25 - xl25) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh25 - yl25) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece25 : Covered c s ceiling edge24 edge25 := single (universal_cell bounds25)
def edge26 : Q := (1861524767 / 2187000000)
theorem interval26 :
    (edge25 : Q) < (edge26 : Q) := by decide +kernel

def xl26 : Q := (1863588810830890212877 / 2361183241434822606848)
def xh26 : Q := (3727177621661780425755 / 4722366482869645213696)
def yl26 : Q := (1217502532229890478153 / 1180591620717411303424)
def yh26 : Q := (4870010128919561912613 / 4722366482869645213696)
theorem bounds26 :
    Universal c s ceiling edge25 edge26 ul uh xl26 xh26 yl26 yh26 := by decide +kernel

def upper26 : Q := (325288155175169546752974860713764838157176927382774713569189059767476578205928675979968451518974693489943190740929143492498969318351308375461107202849 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound26 :
    universalQ c ul xh26 yh26 = upper26 ∧
    upper26 ≤ ceiling := by decide +kernel

theorem grids26 :
    ((xh26 - xl26) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh26 - yl26) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece26 : Covered c s ceiling edge25 edge26 := single (universal_cell bounds26)
def edge27 : Q := (3726935807 / 4374000000)
theorem interval27 :
    (edge26 : Q) < (edge27 : Q) := by decide +kernel

def xl27 : Q := (3728635907913259848151 / 4722366482869645213696)
def xh27 : Q := (466079488489157481019 / 590295810358705651712)
def yl27 : Q := (2434506720521553990145 / 2361183241434822606848)
def yh27 : Q := (4869013441043107980291 / 4722366482869645213696)
theorem bounds27 :
    Universal c s ceiling edge26 edge27 ul uh xl27 xh27 yl27 yh27 := by decide +kernel

def upper27 : Q := (634969518645328170154657361816257904735168765085975022994546237581989527392475882118184022596138102219035413072177217538532231197477834451740203073 / 635708599254610821019462579352330851800611626995840031534021477421169476291666392084588404942998892569202432242377433403292458622055235624022048768)
theorem exactBound27 :
    universalQ c ul xh27 yh27 = upper27 ∧
    upper27 ≤ ceiling := by decide +kernel

theorem grids27 :
    ((xh27 - xl27) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh27 - yl27) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece27 : Covered c s ceiling edge26 edge27 := single (universal_cell bounds27)
def edge28 : Q := (3886273 / 4556250)
theorem interval28 :
    (edge27 : Q) < (edge28 : Q) := by decide +kernel

def xl28 : Q := (1865041414121186875015 / 2361183241434822606848)
def xh28 : Q := (3730082828242373750031 / 4722366482869645213696)
def yl28 : Q := (2432819015101347368713 / 2361183241434822606848)
def yh28 : Q := (4865638030202694737427 / 4722366482869645213696)
theorem bounds28 :
    Universal c s ceiling edge27 edge28 ul uh xl28 xh28 yl28 yh28 := by decide +kernel

def upper28 : Q := (324457632841342737221689870457064773206287980057095297310886398901468003091781252017282863009530588387660235296891940009561718337743451646483991301349 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound28 :
    universalQ c ul xh28 yh28 = upper28 ∧
    upper28 ≤ ceiling := by decide +kernel

theorem grids28 :
    ((xh28 - xl28) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh28 - yl28) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece28 : Covered c s ceiling edge27 edge28 := single (universal_cell bounds28)
def edge29 : Q := (415831211 / 486000000)
theorem interval29 :
    (edge28 : Q) < (edge29 : Q) := by decide +kernel

def xl29 : Q := (3734355525292464925795 / 4722366482869645213696)
def xh29 : Q := (933588881323116231449 / 1180591620717411303424)
def yl29 : Q := (4862628734449739250481 / 4722366482869645213696)
def yh29 : Q := (2431314367224869625241 / 2361183241434822606848)
theorem bounds29 :
    Universal c s ceiling edge28 edge29 ul uh xl29 xh29 yl29 yh29 := by decide +kernel

def upper29 : Q := (5060988025999091171903503872367967965564200073304471923588643419711060969352862532226646900519300266772251623159030757389216134972474104321215777411 / 5085668794036886568155700634818646814404893015966720252272171819369355810333331136676707239543991140553619457939019467226339668976441884992176390144)
theorem exactBound29 :
    universalQ c ul xh29 yh29 = upper29 ∧
    upper29 ≤ ceiling := by decide +kernel

theorem grids29 :
    ((xh29 - xl29) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh29 - yl29) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece29 : Covered c s ceiling edge28 edge29 := single (universal_cell bounds29)
def edge30 : Q := (3886273 / 4500000)
theorem interval30 :
    (edge29 : Q) < (edge30 : Q) := by decide +kernel

def xl30 : Q := (936641005012661569431 / 1180591620717411303424)
def xh30 : Q := (3746564020050646277725 / 4722366482869645213696)
def yl30 : Q := (4853495559357708821987 / 4722366482869645213696)
def yh30 : Q := (1213373889839427205497 / 1180591620717411303424)
theorem bounds30 :
    Universal c s ceiling edge29 edge30 ul uh xl30 xh30 yl30 yh30 := by decide +kernel

def upper30 : Q := (322220003192531866253768723055344659100752897705758521957748636846504169507200633944094979937030605700747372468955238069853365152802925785181769200599 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound30 :
    universalQ c ul xh30 yh30 = upper30 ∧
    upper30 ≤ ceiling := by decide +kernel

theorem grids30 :
    ((xh30 - xl30) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh30 - yl30) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece30 : Covered c s ceiling edge29 edge30 := single (universal_cell bounds30)
def edge31 : Q := (3886273 / 3600000)
theorem interval31 :
    (edge30 : Q) < (edge31 : Q) := by decide +kernel

def xl31 : Q := (478134516171269560963 / 590295810358705651712)
def xh31 : Q := (3825076129370156487705 / 4722366482869645213696)
def yl31 : Q := (301934494325967867899 / 295147905179352825856)
def yh31 : Q := (4830951909215485886385 / 4722366482869645213696)
theorem bounds31 :
    Universal c s ceiling edge30 edge31 ul uh xl31 xh31 yl31 yh31 := by decide +kernel

def upper31 : Q := (318456625100845882154426397978692431767124065484914451723580678655423998829888141370754418394815187269852729450843325475369395120659623828425700479875 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound31 :
    universalQ c ul xh31 yh31 = upper31 ∧
    upper31 ≤ ceiling := by decide +kernel

theorem grids31 :
    ((xh31 - xl31) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh31 - yl31) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece31 : Covered c s ceiling edge30 edge31 := single (universal_cell bounds31)
def edge32 : Q := (3886273 / 3000000)
theorem interval32 :
    (edge31 : Q) < (edge32 : Q) := by decide +kernel

def xl32 : Q := (936641005012661569431 / 1180591620717411303424)
def xh32 : Q := (3746564020050646277725 / 4722366482869645213696)
def yl32 : Q := (491083396591408864213 / 590295810358705651712)
def yh32 : Q := (3928667172731270913705 / 4722366482869645213696)
theorem bounds32 :
    Universal c s ceiling edge31 edge32 ul uh xl32 xh32 yl32 yh32 := by decide +kernel

def upper32 : Q := (175138975509943172504499528855162503504900262903191199167028179083433630028941250532529412984123164347047428533880151290023143294014018108802204988375 / 325482802818360740361964840628393396121913153021870096145418996439638771861333192747309263330815432995431645308097245902485738814492280639499288969216)
theorem exactBound32 :
    universalQ c ul xh32 yh32 = upper32 ∧
    upper32 ≤ ceiling := by decide +kernel

theorem grids32 :
    ((xh32 - xl32) : Q) = ((1 / 4722366482869645213696) : Q) ∧
    ((yh32 - yl32) : Q) = ((1 / 4722366482869645213696) : Q) := by decide +kernel

theorem piece32 : Covered c s ceiling edge31 edge32 := single (universal_cell bounds32)
def edge33 : Q := c
theorem interval33 :
    (edge32 : Q) < (edge33 : Q) := by decide +kernel

theorem area33 :
    9*(vertexProduct edge32 edge33 c)^2 ≤ 4*c := by decide +kernel

theorem piece33 : Covered c s ceiling edge32 edge33 := single (area_cell area33)
theorem roundedWorst :
    (upper16 : Q) ≤ (upper16 : Q) ∧
    (upper17 : Q) ≤ (upper16 : Q) ∧
    (upper18 : Q) ≤ (upper16 : Q) ∧
    (upper19 : Q) ≤ (upper16 : Q) ∧
    (upper20 : Q) ≤ (upper16 : Q) ∧
    (upper21 : Q) ≤ (upper16 : Q) ∧
    (upper22 : Q) ≤ (upper16 : Q) ∧
    (upper23 : Q) ≤ (upper16 : Q) ∧
    (upper24 : Q) ≤ (upper16 : Q) ∧
    (upper25 : Q) ≤ (upper16 : Q) ∧
    (upper26 : Q) ≤ (upper16 : Q) ∧
    (upper27 : Q) ≤ (upper16 : Q) ∧
    (upper28 : Q) ≤ (upper16 : Q) ∧
    (upper29 : Q) ≤ (upper16 : Q) ∧
    (upper30 : Q) ≤ (upper16 : Q) ∧
    (upper31 : Q) ≤ (upper16 : Q) ∧
    (upper32 : Q) ≤ (upper16 : Q) ∧
    ((ceiling - (1 / (10 ^ 12))) : Q) < (upper16 : Q) ∧
    (upper16 : Q) ≤ (ceiling : Q) ∧
    ((up (upper16 * (10 ^ 12))) : Q) = (999999818287 : Q) := by decide +kernel

theorem fullCover : Covered c s ceiling 0 c := by
  simpa only [edge00, edge33, Rat.cast_zero] using (join (join (join (join (join piece01 piece02) (join piece03 piece04)) (join (join piece05 piece06) (join piece07 piece08))) (join (join (join piece09 piece10) (join piece11 piece12)) (join (join piece13 piece14) (join piece15 piece16)))) (join (join (join (join piece17 piece18) (join piece19 piece20)) (join (join piece21 piece22) (join piece23 piece24))) (join (join (join piece25 piece26) (join piece27 piece28)) (join (join piece29 piece30) (join piece31 (join piece32 piece33))))))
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
#print axioms area13
#print axioms piece13
#print axioms interval14
#print axioms area14
#print axioms piece14
#print axioms interval15
#print axioms area15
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
#print axioms interval29
#print axioms bounds29
#print axioms exactBound29
#print axioms grids29
#print axioms piece29
#print axioms interval30
#print axioms bounds30
#print axioms exactBound30
#print axioms grids30
#print axioms piece30
#print axioms interval31
#print axioms bounds31
#print axioms exactBound31
#print axioms grids31
#print axioms piece31
#print axioms interval32
#print axioms bounds32
#print axioms exactBound32
#print axioms grids32
#print axioms piece32
#print axioms interval33
#print axioms area33
#print axioms piece33
#print axioms roundedWorst
#print axioms fullCover
#print axioms finiteExclusion
end CoverTernary
