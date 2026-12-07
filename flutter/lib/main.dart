import 'dart:convert';
import 'package:flutter/material.dart';
import 'package:http/http.dart' as http;

void main() => runApp(const SignalDoctorApp());

class SignalDoctorApp extends StatelessWidget {
  const SignalDoctorApp({super.key});
  @override Widget build(BuildContext context) => MaterialApp(
    title: 'Signal Doctor Pro V6.1.1', debugShowCheckedModeBanner: false,
    theme: ThemeData(useMaterial3: true, brightness: Brightness.dark,
      colorScheme: ColorScheme.fromSeed(seedColor: const Color(0xFF28C7A5), brightness: Brightness.dark),
      scaffoldBackgroundColor: const Color(0xFF08111F), cardColor: const Color(0xFF111E30)),
    home: const HomeScreen());
}

class ApiService {
  // On a physical Android phone, replace with your Ubuntu machine's LAN IP.
  static const baseUrl = String.fromEnvironment('SDP_API_URL', defaultValue: 'http://10.0.2.2:8000/api/v1');
  Future<Map<String,dynamic>> health() async {
    final r=await http.get(Uri.parse('$baseUrl/health')).timeout(const Duration(seconds:8));
    if(r.statusCode!=200) throw Exception('API ${r.statusCode}');
    return jsonDecode(r.body) as Map<String,dynamic>;
  }
  Future<Map<String,dynamic>> analyze(String symbol,String direction,Map<String,dynamic> features) async {
    final r=await http.post(Uri.parse('$baseUrl/signals/analyze'),headers:{'Content-Type':'application/json'},body:jsonEncode({'symbol':symbol,'direction':direction,'features':features})).timeout(const Duration(seconds:15));
    if(r.statusCode!=200) throw Exception('Analysis API ${r.statusCode}: ${r.body}');
    return jsonDecode(r.body) as Map<String,dynamic>;
  }
}

class HomeScreen extends StatefulWidget { const HomeScreen({super.key}); @override State<HomeScreen> createState()=>_HomeScreenState(); }
class _HomeScreenState extends State<HomeScreen> {
  int tab=0; String apiStatus='Not checked'; String apiVersion='—'; String symbol='RELIANCE'; String direction='LONG';
  final entry=TextEditingController(text:'1000'); final sl=TextEditingController(text:'990'); final t1=TextEditingController(text:'1020');
  Map<String,dynamic>? report; String? error; bool busy=false;
  final api=ApiService();
  @override void initState(){super.initState(); _checkApi();}
  Future<void> _checkApi() async { try {final x=await api.health(); if(!mounted)return; setState(() { apiStatus='Connected'; apiVersion='${x['version']??'—'}'; });} catch(e){if(!mounted)return;setState(() { apiStatus='Offline: $e'; });} }
  Future<void> _analyze() async {
    setState(() { busy=true; error=null; report=null; });
    try {
      final p=double.parse(entry.text), s=double.parse(sl.text), target=double.parse(t1.text);
      final risk=(p-s).abs(); final reward=(target-p).abs();
      final r=await api.analyze(symbol,direction,{'price':p,'rr_t1':risk>0?reward/risk:null,'entry':p,'sl':s,'t1':target});
      if(mounted)setState(() { report=r; });
    } catch(e){if(mounted)setState(() { error=e.toString(); });}
    finally{if(mounted)setState(() { busy=false; });}
  }
  @override Widget build(BuildContext context) {
    final pages=[_dashboard(),_signalPage(),_modulePage(),_settingsPage()];
    return Scaffold(body:SafeArea(child:pages[tab]),bottomNavigationBar:NavigationBar(selectedIndex:tab,onDestinationSelected:(v)=>setState(()=>tab=v),destinations:const [NavigationDestination(icon:Icon(Icons.dashboard_outlined),label:'Home'),NavigationDestination(icon:Icon(Icons.monitor_heart_outlined),label:'Signals'),NavigationDestination(icon:Icon(Icons.grid_view),label:'Modules'),NavigationDestination(icon:Icon(Icons.settings_outlined),label:'Settings')]));
  }
  Widget _header(String sub)=>Padding(padding:const EdgeInsets.fromLTRB(18,18,18,8),child:Column(crossAxisAlignment:CrossAxisAlignment.start,children:[const Text('SIGNAL DOCTOR PRO',style:TextStyle(fontSize:12,letterSpacing:2,color:Color(0xFF28C7A5),fontWeight:FontWeight.bold)),const SizedBox(height:5),const Text('V6.1.1',style:TextStyle(fontSize:28,fontWeight:FontWeight.w800)),Text(sub,style:TextStyle(color:Colors.white.withOpacity(.6)))]));
  Widget _card(String title,Widget child)=>Card(margin:const EdgeInsets.symmetric(horizontal:16,vertical:7),child:Padding(padding:const EdgeInsets.all(16),child:Column(crossAxisAlignment:CrossAxisAlignment.start,children:[Text(title,style:const TextStyle(fontWeight:FontWeight.bold,fontSize:16)),const SizedBox(height:12),child])));
  Widget _dashboard()=>ListView(children:[_header('Trading intelligence overview'),_card('SYSTEM STATUS',Row(children:[const Icon(Icons.circle,size:10,color:Color(0xFFFFB74D)),const SizedBox(width:8),Expanded(child:Text('Backend: $apiStatus')),Text('API $apiVersion',style:const TextStyle(color:Color(0xFF28C7A5)))])),_card('V6 INTELLIGENCE MODULES',const Column(children:[_ModuleLine(Icons.analytics,'Signal validation','V5.4.18-derived scoring engine'),_ModuleLine(Icons.psychology,'ML probability','Disabled until a validated model is deployed'),_ModuleLine(Icons.candlestick_chart,'Market data','Upstox integration pending configuration'),_ModuleLine(Icons.history,'Backtesting & journal','Backend foundation included')])),_card('IMPORTANT MODEL STATUS',const Text('No win probability is displayed until a trained model passes chronological validation and calibration. Signal quality score is not a win probability.'))]);
  Widget _signalPage()=>ListView(children:[_header('Signal analysis'),_card('SIGNAL INPUT',Column(children:[TextField(decoration:const InputDecoration(labelText:'Symbol'),onChanged:(v)=>symbol=v),const SizedBox(height:8),DropdownButtonFormField<String>(value:direction,decoration:const InputDecoration(labelText:'Direction'),items:const [DropdownMenuItem(value:'LONG',child:Text('LONG')),DropdownMenuItem(value:'SHORT',child:Text('SHORT'))],onChanged:(v)=>setState(()=>direction=v??'LONG')),_field('Entry',entry),_field('Stop loss',sl),_field('Target 1',t1),const SizedBox(height:12),SizedBox(width:double.infinity,child:FilledButton.icon(onPressed:busy?null:_analyze,icon:const Icon(Icons.analytics),label:Text(busy?'ANALYSING...':'ANALYSE SIGNAL')))])),if(error!=null)_card('ERROR',Text(error!,style:const TextStyle(color:Colors.redAccent))),if(report!=null)_card('ANALYSIS REPORT',_reportView())]);
  Widget _field(String label,TextEditingController c)=>Padding(padding:const EdgeInsets.only(top:8),child:TextField(controller:c,keyboardType:const TextInputType.numberWithOptions(decimal:true),decoration:InputDecoration(labelText:label)));
  Widget _reportView()=>Column(crossAxisAlignment:CrossAxisAlignment.start,children:[_metric('Score','${report!['score']}/100'),_metric('Grade','${report!['grade']}'),_metric('Action','${report!['action']}'),_metric('Evidence completeness','${report!['data_quality']??'—'}'),const SizedBox(height:8),const Text('Reasons',style:TextStyle(fontWeight:FontWeight.bold)),...(report!['reasons'] as List? ?? []).map((x)=>Padding(padding:const EdgeInsets.only(top:5),child:Text('• $x'))),const SizedBox(height:8),const Text('This score is a heuristic quality ranking, not a probability of profit.',style:TextStyle(color:Color(0xFFFFC46B),fontSize:12))]);
  Widget _metric(String k,String v)=>Padding(padding:const EdgeInsets.symmetric(vertical:4),child:Row(mainAxisAlignment:MainAxisAlignment.spaceBetween,children:[Text(k,style:TextStyle(color:Colors.white.withOpacity(.65))),Text(v,style:const TextStyle(fontWeight:FontWeight.bold))]));
  Widget _modulePage()=>ListView(children:[_header('V6.1.1 modules'),_card('APPLICATION MODULES',const Column(children:[_ModuleLine(Icons.dashboard,'Dashboard','Implemented'),_ModuleLine(Icons.fact_check,'Signal analysis','API-connected'),_ModuleLine(Icons.candlestick_chart,'Pattern intelligence','Backend endpoint'),_ModuleLine(Icons.auto_graph,'ML predictions','Model registry pending'),_ModuleLine(Icons.science,'ML training','Worker implementation pending'),_ModuleLine(Icons.history,'Backtesting','Expansion pending'),_ModuleLine(Icons.book,'Trade journal','Database foundation'),_ModuleLine(Icons.shield,'Risk management','Expansion pending'),_ModuleLine(Icons.cloud,'Cloud sync','Firebase integration pending'),_ModuleLine(Icons.admin_panel_settings,'Admin & billing','Production integration pending')]))]);
  Widget _settingsPage()=>ListView(children:[_header('Settings & connectivity'),_card('BACKEND CONNECTION',Column(crossAxisAlignment:CrossAxisAlignment.start,children:[Text('API URL: ${ApiService.baseUrl}'),const SizedBox(height:10),Text('Status: $apiStatus'),const SizedBox(height:10),FilledButton(onPressed:_checkApi,child:const Text('CHECK BACKEND'))])),_card('BUILD INFORMATION',const Text('Signal Doctor Pro V6.1.1 • Flutter client • Android. Never paste your Upstox access token into screenshots or public repositories.'))]);
}
class _ModuleLine extends StatelessWidget {final IconData icon;final String title,sub;const _ModuleLine(this.icon,this.title,this.sub);@override Widget build(BuildContext context)=>Padding(padding:const EdgeInsets.symmetric(vertical:7),child:Row(children:[Icon(icon,color:const Color(0xFF28C7A5)),const SizedBox(width:12),Expanded(child:Column(crossAxisAlignment:CrossAxisAlignment.start,children:[Text(title,style:const TextStyle(fontWeight:FontWeight.w600)),Text(sub,style:TextStyle(fontSize:12,color:Colors.white.withOpacity(.55)))]))]));}
