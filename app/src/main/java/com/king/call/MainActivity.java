package com.king.call;

import android.Manifest;
import android.app.Activity;
import android.app.AlertDialog;
import android.content.Context;
import android.content.DialogInterface;
import android.content.SharedPreferences;
import android.content.pm.PackageManager;
import android.graphics.Bitmap;
import android.graphics.Color;
import android.graphics.Typeface;
import android.graphics.drawable.GradientDrawable;
import android.media.AudioManager;
import android.media.Ringtone;
import android.media.RingtoneManager;
import android.net.Uri;
import android.net.wifi.WifiManager;
import android.os.Build;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.PowerManager;
import android.os.VibrationEffect;
import android.os.Vibrator;
import android.text.InputType;
import android.view.Gravity;
import android.view.TextureView;
import android.view.View;
import android.view.ViewGroup;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.EditText;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ScrollView;
import android.widget.TextView;
import android.widget.Toast;

import org.json.JSONArray;
import org.json.JSONObject;

import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.net.InetSocketAddress;
import java.net.ServerSocket;
import java.net.Socket;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.Date;
import java.util.HashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.UUID;
import java.util.concurrent.ConcurrentHashMap;

/**
 * قريب LAN — real local-network calling and messaging.
 * No internet, no cloud, no account: UDP broadcast discovery, TCP
 * signalling/messages, and direct UDP audio/video between devices
 * on the same Wi-Fi / hotspot network.
 */
public class MainActivity extends Activity {

    private static final int BG = Color.parseColor("#0B1220");
    private static final int CARD = Color.parseColor("#16213A");
    private static final int CARD_LIGHT = Color.parseColor("#1E2E52");
    private static final int ACCENT = Color.parseColor("#14B8A6");
    private static final int VIOLET = Color.parseColor("#7C3AED");
    private static final int MUTED = Color.parseColor("#94A3B8");
    private static final int DANGER = Color.parseColor("#EF4444");

    private static class Msg {
        String text; boolean mine; long time;
        Msg(String text, boolean mine, long time) {
            this.text = text; this.mine = mine; this.time = time;
        }
    }

    private final Handler ui = new Handler(Looper.getMainLooper());
    private SharedPreferences prefs;
    private String deviceId;
    private String myName;

    private final ConcurrentHashMap<String, Peer> peers = new ConcurrentHashMap<>();
    private final Map<String, List<Msg>> chats = new HashMap<>();
    private volatile String selectedPeerId;
    private String lastPeerSignature = "";

    private volatile boolean alive = true;
    private DatagramSocket discoverySocket;
    private ServerSocket tcpServer;
    private WifiManager.MulticastLock multicastLock;

    // Call state
    private volatile boolean inCall;
    private volatile boolean dialing;
    private volatile Peer callPeer;
    private boolean videoEnabled;
    private boolean speakerOn;
    private long callStartedAt;
    private volatile long lastPacketAt;
    private AudioCall audioCall;
    private VideoLink videoLink;
    private CameraStreamer cameraStreamer;
    private PowerManager.WakeLock wakeLock;
    private Ringtone ringtone;

    // Pending incoming invite (socket kept open until answered)
    private volatile Socket pendingSocket;
    private volatile BufferedWriter pendingWriter;
    private volatile Peer pendingPeer;
    private boolean pendingVideo;
    private AlertDialog incomingDialog;

    // Views
    private TextView myIpText;
    private EditText nameInput;
    private EditText ipInput;
    private LinearLayout peersLayout;
    private TextView selectedText;
    private LinearLayout messagesLayout;
    private ScrollView messagesScroll;
    private EditText messageInput;
    private FrameLayout callOverlay;
    private ImageView remoteImage;
    private LinearLayout callPlaceholder;
    private TextView callAvatar;
    private TextView callNameText;
    private TextView callStatusText;
    private TextureView localPreview;
    private Button muteButton;
    private Button speakerButton;
    private Button cameraButton;

    private final Runnable ticker = new Runnable() {
        @Override public void run() {
            if (!alive) return;
            prunePeers();
            refreshPeersIfChanged();
            refreshStatus();
            if (inCall) {
                long elapsed = (System.currentTimeMillis() - callStartedAt) / 1000;
                callStatusText.setText(String.format(Locale.US, "%02d:%02d",
                        elapsed / 60, elapsed % 60)
                        + (videoEnabled ? "  •  مكالمة فيديو" : "  •  مكالمة صوتية"));
                if (System.currentTimeMillis() - lastPacketAt > 12000) {
                    toast("انقطع الاتصال بالطرف الآخر");
                    endCall(false);
                }
            }
            ui.postDelayed(this, 1000);
        }
    };

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        prefs = getSharedPreferences("qareeb", MODE_PRIVATE);
        deviceId = prefs.getString("deviceId", null);
        if (deviceId == null) {
            deviceId = UUID.randomUUID().toString();
            prefs.edit().putString("deviceId", deviceId).apply();
        }
        myName = prefs.getString("name", Build.MODEL);
        loadChats();
        buildUi();
        requestPermissionsIfNeeded();
        acquireMulticastLock();
        startDiscovery();
        startTcpServer();
        ui.post(ticker);
    }

    @Override
    protected void onDestroy() {
        alive = false;
        ui.removeCallbacks(ticker);
        endCall(false);
        dismissIncoming(false);
        try { if (discoverySocket != null) discoverySocket.close(); } catch (Exception ignored) {}
        try { if (tcpServer != null) tcpServer.close(); } catch (Exception ignored) {}
        try { if (multicastLock != null && multicastLock.isHeld()) multicastLock.release(); }
        catch (Exception ignored) {}
        super.onDestroy();
    }

    // ------------------------------------------------------------- UI build

    private int dp(int v) {
        return Math.round(v * getResources().getDisplayMetrics().density);
    }

    private GradientDrawable rounded(int color, int radiusDp) {
        GradientDrawable d = new GradientDrawable();
        d.setColor(color);
        d.setCornerRadius(dp(radiusDp));
        return d;
    }

    private TextView text(String s, int sizeSp, int color, boolean bold) {
        TextView t = new TextView(this);
        t.setText(s);
        t.setTextSize(sizeSp);
        t.setTextColor(color);
        if (bold) t.setTypeface(Typeface.DEFAULT_BOLD);
        return t;
    }

    private Button button(String label, int bgColor) {
        Button b = new Button(this);
        b.setText(label);
        b.setTextColor(Color.WHITE);
        b.setTextSize(14);
        b.setAllCaps(false);
        b.setBackground(rounded(bgColor, 12));
        b.setPadding(dp(14), dp(8), dp(14), dp(8));
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        lp.setMargins(dp(4), dp(4), dp(4), dp(4));
        b.setLayoutParams(lp);
        return b;
    }

    private EditText input(String hint, int inputType) {
        EditText e = new EditText(this);
        e.setHint(hint);
        e.setHintTextColor(MUTED);
        e.setTextColor(Color.WHITE);
        e.setTextSize(15);
        e.setSingleLine(true);
        e.setInputType(inputType);
        e.setBackground(rounded(CARD_LIGHT, 12));
        e.setPadding(dp(14), dp(10), dp(14), dp(10));
        return e;
    }

    private LinearLayout card() {
        LinearLayout l = new LinearLayout(this);
        l.setOrientation(LinearLayout.VERTICAL);
        l.setBackground(rounded(CARD, 16));
        l.setPadding(dp(14), dp(12), dp(14), dp(12));
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        lp.setMargins(0, dp(6), 0, dp(6));
        l.setLayoutParams(lp);
        return l;
    }

    private void buildUi() {
        FrameLayout root = new FrameLayout(this);
        root.setBackgroundColor(BG);
        root.setLayoutDirection(View.LAYOUT_DIRECTION_RTL);

        LinearLayout main = new LinearLayout(this);
        main.setOrientation(LinearLayout.VERTICAL);
        main.setPadding(dp(16), dp(16), dp(16), dp(12));
        root.addView(main, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        // Header
        LinearLayout header = new LinearLayout(this);
        header.setOrientation(LinearLayout.VERTICAL);
        GradientDrawable grad = new GradientDrawable(
                GradientDrawable.Orientation.LEFT_RIGHT, new int[]{VIOLET, ACCENT});
        grad.setCornerRadius(dp(18));
        header.setBackground(grad);
        header.setPadding(dp(18), dp(16), dp(18), dp(16));
        header.addView(text("قريب LAN", 26, Color.WHITE, true));
        header.addView(text("صوت وفيديو ورسائل داخل شبكتك المحلية — بدون إنترنت إطلاقًا",
                14, Color.WHITE, false));
        main.addView(header);

        // Identity / status
        LinearLayout status = card();
        LinearLayout nameRow = new LinearLayout(this);
        nameRow.setOrientation(LinearLayout.HORIZONTAL);
        nameRow.setGravity(Gravity.CENTER_VERTICAL);
        nameInput = input("اسمك على الشبكة", InputType.TYPE_CLASS_TEXT);
        nameInput.setText(myName);
        nameRow.addView(nameInput, new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        Button saveName = button("حفظ الاسم", ACCENT);
        saveName.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                String n = nameInput.getText().toString().trim();
                if (n.isEmpty()) return;
                myName = n;
                prefs.edit().putString("name", myName).apply();
                sendDiscovery();
                toast("تم حفظ الاسم");
            }
        });
        nameRow.addView(saveName);
        status.addView(nameRow);
        myIpText = text("", 14, MUTED, false);
        myIpText.setPadding(0, dp(8), 0, 0);
        status.addView(myIpText);
        main.addView(status);

        // Manual IP
        LinearLayout manualRow = new LinearLayout(this);
        manualRow.setOrientation(LinearLayout.HORIZONTAL);
        manualRow.setGravity(Gravity.CENTER_VERTICAL);
        ipInput = input("أو أدخل IP الجهاز يدويًا: 192.168.1.5",
                InputType.TYPE_CLASS_NUMBER | InputType.TYPE_NUMBER_FLAG_DECIMAL);
        ipInput.setLayoutDirection(View.LAYOUT_DIRECTION_LTR);
        manualRow.addView(ipInput, new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        Button addIp = button("إضافة", VIOLET);
        addIp.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { addManualPeer(); }
        });
        manualRow.addView(addIp);
        main.addView(manualRow);

        // Peers
        LinearLayout peersTitle = new LinearLayout(this);
        peersTitle.setOrientation(LinearLayout.HORIZONTAL);
        peersTitle.setGravity(Gravity.CENTER_VERTICAL);
        TextView pt = text("الأجهزة القريبة على نفس الشبكة", 17, Color.WHITE, true);
        peersTitle.addView(pt, new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        Button rescan = button("بحث 🔄", CARD_LIGHT);
        rescan.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                sendDiscovery();
                toast("جاري البحث في الشبكة المحلية…");
            }
        });
        peersTitle.addView(rescan);
        main.addView(peersTitle);

        ScrollView peersScroll = new ScrollView(this);
        peersLayout = new LinearLayout(this);
        peersLayout.setOrientation(LinearLayout.VERTICAL);
        peersScroll.addView(peersLayout);
        main.addView(peersScroll, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(168)));

        // Selected peer actions
        LinearLayout actions = card();
        selectedText = text("اختر جهازًا لبدء المحادثة أو الاتصال", 15, Color.WHITE, true);
        actions.addView(selectedText);
        LinearLayout callRow = new LinearLayout(this);
        callRow.setOrientation(LinearLayout.HORIZONTAL);
        Button audioBtn = button("📞  مكالمة صوتية", ACCENT);
        audioBtn.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { startOutgoingCall(false); }
        });
        Button videoBtn = button("🎥  مكالمة فيديو", VIOLET);
        videoBtn.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { startOutgoingCall(true); }
        });
        callRow.addView(audioBtn, new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        callRow.addView(videoBtn, new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        actions.addView(callRow);
        main.addView(actions);

        // Messages
        messagesScroll = new ScrollView(this);
        messagesLayout = new LinearLayout(this);
        messagesLayout.setOrientation(LinearLayout.VERTICAL);
        messagesLayout.setLayoutDirection(View.LAYOUT_DIRECTION_LTR);
        messagesLayout.setPadding(dp(4), dp(6), dp(4), dp(6));
        messagesScroll.addView(messagesLayout);
        main.addView(messagesScroll, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f));

        LinearLayout inputRow = new LinearLayout(this);
        inputRow.setOrientation(LinearLayout.HORIZONTAL);
        inputRow.setGravity(Gravity.CENTER_VERTICAL);
        messageInput = input("اكتب رسالة…", InputType.TYPE_CLASS_TEXT
                | InputType.TYPE_TEXT_FLAG_MULTI_LINE);
        messageInput.setSingleLine(false);
        messageInput.setMaxLines(3);
        inputRow.addView(messageInput, new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));
        Button sendBtn = button("إرسال", ACCENT);
        sendBtn.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { sendMessage(); }
        });
        inputRow.addView(sendBtn);
        main.addView(inputRow);

        root.addView(buildCallOverlay(), new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        setContentView(root);
        refreshStatus();
        renderPeers();
        renderMessages();
    }

    private Button circleButton(String label, int bgColor) {
        Button b = new Button(this);
        b.setText(label);
        b.setTextSize(20);
        b.setTextColor(Color.WHITE);
        b.setAllCaps(false);
        GradientDrawable d = new GradientDrawable();
        d.setShape(GradientDrawable.OVAL);
        d.setColor(bgColor);
        b.setBackground(d);
        LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(dp(60), dp(60));
        lp.setMargins(dp(8), dp(8), dp(8), dp(8));
        b.setLayoutParams(lp);
        b.setPadding(0, 0, 0, 0);
        return b;
    }

    private FrameLayout buildCallOverlay() {
        callOverlay = new FrameLayout(this);
        callOverlay.setBackgroundColor(Color.parseColor("#05080F"));
        callOverlay.setVisibility(View.GONE);

        remoteImage = new ImageView(this);
        remoteImage.setScaleType(ImageView.ScaleType.CENTER_CROP);
        callOverlay.addView(remoteImage, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        callPlaceholder = new LinearLayout(this);
        callPlaceholder.setOrientation(LinearLayout.VERTICAL);
        callPlaceholder.setGravity(Gravity.CENTER);
        callAvatar = text("؟", 44, Color.WHITE, true);
        callAvatar.setGravity(Gravity.CENTER);
        GradientDrawable avatarBg = new GradientDrawable();
        avatarBg.setShape(GradientDrawable.OVAL);
        avatarBg.setColor(VIOLET);
        callAvatar.setBackground(avatarBg);
        LinearLayout.LayoutParams avatarLp = new LinearLayout.LayoutParams(dp(120), dp(120));
        avatarLp.gravity = Gravity.CENTER_HORIZONTAL;
        callPlaceholder.addView(callAvatar, avatarLp);
        callNameText = text("", 24, Color.WHITE, true);
        callNameText.setGravity(Gravity.CENTER);
        callNameText.setPadding(0, dp(16), 0, dp(4));
        callPlaceholder.addView(callNameText);
        callStatusText = text("", 15, MUTED, false);
        callStatusText.setGravity(Gravity.CENTER);
        callPlaceholder.addView(callStatusText);
        callOverlay.addView(callPlaceholder, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        localPreview = new TextureView(this);
        FrameLayout.LayoutParams previewLp =
                new FrameLayout.LayoutParams(dp(112), dp(152));
        previewLp.gravity = Gravity.TOP | Gravity.START;
        previewLp.setMargins(dp(16), dp(48), dp(16), dp(16));
        callOverlay.addView(localPreview, previewLp);

        LinearLayout controls = new LinearLayout(this);
        controls.setOrientation(LinearLayout.HORIZONTAL);
        controls.setGravity(Gravity.CENTER);
        controls.setPadding(dp(8), dp(8), dp(8), dp(28));
        muteButton = circleButton("🎙️", CARD_LIGHT);
        muteButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                if (audioCall == null) return;
                audioCall.setMuted(!audioCall.isMuted());
                muteButton.setText(audioCall.isMuted() ? "🔇" : "🎙️");
                toast(audioCall.isMuted() ? "تم كتم الميكروفون" : "الميكروفون يعمل");
            }
        });
        speakerButton = circleButton("🔊", CARD_LIGHT);
        speakerButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { setSpeaker(!speakerOn); }
        });
        Button switchButton = circleButton("🔄", CARD_LIGHT);
        switchButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                if (cameraStreamer != null && videoEnabled) cameraStreamer.switchCamera();
            }
        });
        cameraButton = circleButton("🎥", CARD_LIGHT);
        cameraButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) { toggleCamera(); }
        });
        Button endButton = circleButton("📞", DANGER);
        endButton.setRotation(135f);
        endButton.setOnClickListener(new View.OnClickListener() {
            @Override public void onClick(View v) {
                if (dialing) {
                    dialing = false;
                    if (callPeer != null) sendControl(callPeer, "END");
                    hideCallUi();
                } else {
                    endCall(true);
                }
            }
        });
        controls.addView(muteButton);
        controls.addView(speakerButton);
        controls.addView(switchButton);
        controls.addView(cameraButton);
        controls.addView(endButton);
        FrameLayout.LayoutParams controlsLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        controlsLp.gravity = Gravity.BOTTOM | Gravity.CENTER_HORIZONTAL;
        callOverlay.addView(controls, controlsLp);
        return callOverlay;
    }

    // ------------------------------------------------------------ status/UI

    private void refreshStatus() {
        String ip = LanUtil.localIp();
        if (ip == null) {
            myIpText.setText("⚠️ غير متصل بشبكة محلية — فعّل الواي فاي أو نقطة الاتصال، "
                    + "واتصل الجهازان بنفس الشبكة (لا حاجة للإنترنت).");
        } else {
            myIpText.setText("عنوانك على الشبكة: " + ip
                    + "  •  الاتصال مباشر بين الأجهزة، بدون أي سيرفر");
        }
    }

    private void prunePeers() {
        long now = System.currentTimeMillis();
        for (Peer p : peers.values()) {
            if (!p.manual && now - p.lastSeen > 9000) peers.remove(p.id);
        }
        if (selectedPeerId != null && !peers.containsKey(selectedPeerId)
                && !chats.containsKey(selectedPeerId)) {
            selectedPeerId = null;
        }
    }

    private void refreshPeersIfChanged() {
        List<Peer> list = sortedPeers();
        StringBuilder sig = new StringBuilder();
        for (Peer p : list) sig.append(p.id).append('|').append(p.ip)
                .append('|').append(p.name).append(';');
        sig.append('#').append(selectedPeerId);
        if (!sig.toString().equals(lastPeerSignature)) {
            lastPeerSignature = sig.toString();
            renderPeers();
        }
    }

    private List<Peer> sortedPeers() {
        List<Peer> list = new ArrayList<>(peers.values());
        Collections.sort(list, new Comparator<Peer>() {
            @Override public int compare(Peer a, Peer b) {
                return a.name.compareToIgnoreCase(b.name);
            }
        });
        return list;
    }

    private void renderPeers() {
        peersLayout.removeAllViews();
        List<Peer> list = sortedPeers();
        if (list.isEmpty()) {
            TextView empty = text("جاري البحث… تأكد أن الجهاز الآخر على نفس الواي فاي "
                    + "وأن التطبيق مفتوح عنده. بعض الراوترات تمنع تواصل الأجهزة "
                    + "(عزل العملاء) — جرّب نقطة اتصال الجوال عندها.",
                    14, MUTED, false);
            empty.setPadding(dp(8), dp(14), dp(8), dp(14));
            peersLayout.addView(empty);
            return;
        }
        for (final Peer peer : list) {
            LinearLayout row = new LinearLayout(this);
            row.setOrientation(LinearLayout.HORIZONTAL);
            row.setGravity(Gravity.CENTER_VERTICAL);
            boolean selected = peer.id.equals(selectedPeerId);
            GradientDrawable bg = rounded(selected ? CARD_LIGHT : CARD, 14);
            if (selected) bg.setStroke(dp(2), ACCENT);
            row.setBackground(bg);
            row.setPadding(dp(12), dp(10), dp(12), dp(10));
            LinearLayout.LayoutParams rowLp = new LinearLayout.LayoutParams(
                    ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            rowLp.setMargins(0, dp(4), 0, dp(4));
            row.setLayoutParams(rowLp);

            TextView avatar = text(initial(peer.name), 18, Color.WHITE, true);
            avatar.setGravity(Gravity.CENTER);
            GradientDrawable avatarBg = new GradientDrawable();
            avatarBg.setShape(GradientDrawable.OVAL);
            avatarBg.setColor(ACCENT);
            avatar.setBackground(avatarBg);
            row.addView(avatar, new LinearLayout.LayoutParams(dp(46), dp(46)));

            LinearLayout info = new LinearLayout(this);
            info.setOrientation(LinearLayout.VERTICAL);
            info.setPadding(dp(12), 0, dp(12), 0);
            info.addView(text(peer.name, 16, Color.WHITE, true));
            info.addView(text("🟢 " + peer.ip + (peer.manual ? "  •  يدوي" : ""),
                    13, MUTED, false));
            row.addView(info, new LinearLayout.LayoutParams(
                    0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f));

            Button chatBtn = button("💬", CARD_LIGHT);
            chatBtn.setOnClickListener(new View.OnClickListener() {
                @Override public void onClick(View v) { selectPeer(peer); }
            });
            Button callBtn = button("📞", ACCENT);
            callBtn.setOnClickListener(new View.OnClickListener() {
                @Override public void onClick(View v) {
                    selectPeer(peer);
                    startOutgoingCall(false);
                }
            });
            Button vidBtn = button("🎥", VIOLET);
            vidBtn.setOnClickListener(new View.OnClickListener() {
                @Override public void onClick(View v) {
                    selectPeer(peer);
                    startOutgoingCall(true);
                }
            });
            row.addView(chatBtn);
            row.addView(callBtn);
            row.addView(vidBtn);
            row.setOnClickListener(new View.OnClickListener() {
                @Override public void onClick(View v) { selectPeer(peer); }
            });
            peersLayout.addView(row);
        }
    }

    private String initial(String name) {
        if (name == null || name.trim().isEmpty()) return "؟";
        return name.trim().substring(0, 1).toUpperCase(Locale.ROOT);
    }

    private void selectPeer(Peer peer) {
        selectedPeerId = peer.id;
        selectedText.setText("المحادثة مع " + peer.name + "  (" + peer.ip + ")");
        lastPeerSignature = "";
        refreshPeersIfChanged();
        renderMessages();
    }

    private Peer selectedPeer() {
        return selectedPeerId != null ? peers.get(selectedPeerId) : null;
    }

    private void renderMessages() {
        messagesLayout.removeAllViews();
        List<Msg> list;
        synchronized (chats) {
            List<Msg> stored = selectedPeerId != null ? chats.get(selectedPeerId) : null;
            list = stored != null ? new ArrayList<>(stored) : null;
        }
        if (list == null || list.isEmpty()) {
            TextView empty = text(selectedPeerId == null
                    ? "اختر جهازًا من القائمة، ثم اكتب رسالتك هنا."
                    : "لا رسائل بعد — ابدأ المحادثة 👋", 14, MUTED, false);
            empty.setGravity(Gravity.CENTER);
            empty.setPadding(dp(8), dp(16), dp(8), dp(16));
            messagesLayout.addView(empty);
            return;
        }
        SimpleDateFormat fmt = new SimpleDateFormat("HH:mm", Locale.getDefault());
        for (Msg m : list) {
            FrameLayout wrap = new FrameLayout(this);
            TextView bubble = text(m.text + "\n" + fmt.format(new Date(m.time)),
                    15, Color.WHITE, false);
            bubble.setLayoutDirection(View.LAYOUT_DIRECTION_RTL);
            bubble.setBackground(rounded(m.mine ? ACCENT : CARD_LIGHT, 14));
            bubble.setPadding(dp(12), dp(8), dp(12), dp(8));
            FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(
                    ViewGroup.LayoutParams.WRAP_CONTENT, ViewGroup.LayoutParams.WRAP_CONTENT);
            lp.gravity = m.mine ? Gravity.END : Gravity.START;
            lp.setMargins(dp(4), dp(3), dp(4), dp(3));
            wrap.addView(bubble, lp);
            messagesLayout.addView(wrap);
        }
        messagesScroll.post(new Runnable() {
            @Override public void run() {
                messagesScroll.fullScroll(View.FOCUS_DOWN);
            }
        });
    }

    private void addMessage(String peerId, String textValue, boolean mine) {
      synchronized (chats) {
        List<Msg> list = chats.get(peerId);
        if (list == null) {
            list = new ArrayList<>();
            chats.put(peerId, list);
        }
        list.add(new Msg(textValue, mine, System.currentTimeMillis()));
        while (list.size() > 300) list.remove(0);
        saveChats();
      }
        ui.post(new Runnable() {
            @Override public void run() {
                if (peerId.equals(selectedPeerId)) renderMessages();
            }
        });
    }

    // ------------------------------------------------------------ discovery

    private void acquireMulticastLock() {
        try {
            WifiManager wifi = (WifiManager) getApplicationContext()
                    .getSystemService(Context.WIFI_SERVICE);
            if (wifi != null) {
                multicastLock = wifi.createMulticastLock("qareeb-lan");
                multicastLock.setReferenceCounted(false);
                multicastLock.acquire();
            }
        } catch (Exception ignored) {}
    }

    private void startDiscovery() {
        Thread listen = new Thread(new Runnable() {
            @Override public void run() {
                try {
                    discoverySocket = new DatagramSocket(null);
                    discoverySocket.setReuseAddress(true);
                    discoverySocket.setBroadcast(true);
                    discoverySocket.bind(new InetSocketAddress(LanUtil.DISCOVERY_PORT));
                    byte[] buf = new byte[2048];
                    while (alive) {
                        DatagramPacket p = new DatagramPacket(buf, buf.length);
                        discoverySocket.receive(p);
                        String data = new String(p.getData(), 0, p.getLength(),
                                StandardCharsets.UTF_8);
                        handleDiscovery(data, p.getAddress().getHostAddress());
                    }
                } catch (Exception ignored) {}
            }
        }, "qareeb-discovery-listen");
        listen.start();

        Thread announce = new Thread(new Runnable() {
            @Override public void run() {
                while (alive) {
                    sendDiscovery();
                    try { Thread.sleep(2000); } catch (InterruptedException e) { return; }
                }
            }
        }, "qareeb-discovery-announce");
        announce.start();
    }

    private void sendDiscovery() {
        new Thread(new Runnable() {
            @Override public void run() {
                DatagramSocket socket = null;
                try {
                    socket = new DatagramSocket();
                    socket.setBroadcast(true);
                    String payload = "QAREEB/1\t" + deviceId + "\t"
                            + LanUtil.b64(myName) + "\t" + LanUtil.TCP_PORT;
                    byte[] bytes = payload.getBytes(StandardCharsets.UTF_8);
                    for (InetAddress addr : LanUtil.broadcastAddresses()) {
                        try {
                            socket.send(new DatagramPacket(bytes, bytes.length,
                                    addr, LanUtil.DISCOVERY_PORT));
                        } catch (Exception ignored) {}
                    }
                } catch (Exception ignored) {
                } finally {
                    if (socket != null) socket.close();
                }
            }
        }).start();
    }

    private void handleDiscovery(String data, String fromIp) {
        String[] parts = data.split("\t");
        if (parts.length < 4 || !"QAREEB/1".equals(parts[0])) return;
        String id = parts[1];
        if (id.equals(deviceId)) return;
        String name = LanUtil.unb64(parts[2]);
        int port = LanUtil.TCP_PORT;
        try { port = Integer.parseInt(parts[3]); } catch (Exception ignored) {}
        upsertPeer(id, name, fromIp, port, false);
    }

    private Peer upsertPeer(String id, String name, String ip, int port, boolean manual) {
        // Merge a manually-added entry for the same IP into the real device.
        for (Peer existing : new ArrayList<>(peers.values())) {
            if (existing.ip.equals(ip) && !existing.id.equals(id)) {
                peers.remove(existing.id);
                List<Msg> moved = chats.remove(existing.id);
                if (moved != null && !chats.containsKey(id)) chats.put(id, moved);
                if (existing.id.equals(selectedPeerId)) selectedPeerId = id;
            }
        }
        Peer peer = peers.get(id);
        if (peer == null) {
            peer = new Peer(id, name, ip, port);
            peers.put(id, peer);
        } else {
            peer.name = name;
            peer.ip = ip;
            peer.tcpPort = port;
        }
        peer.manual = peer.manual || manual;
        peer.lastSeen = System.currentTimeMillis();
        return peer;
    }

    private void addManualPeer() {
        final String ip = ipInput.getText().toString().trim();
        if (!LanUtil.isValidIpv4(ip)) {
            toast("أدخل عنوان IP صحيح، مثل 192.168.1.5");
            return;
        }
        if (ip.equals(LanUtil.localIp())) {
            toast("هذا عنوان جهازك أنت");
            return;
        }
        final Peer manual = upsertPeer("manual-" + ip, "جهاز " + ip, ip,
                LanUtil.TCP_PORT, true);
        selectPeer(manual);
        toast("جاري التحقق من الجهاز…");
        // Ask the device who it is; upgrades the entry with its real name/id.
        sendLineAsync(manual, "PING\t" + deviceId + "\t" + LanUtil.b64(myName),
                new LineCallback() {
                    @Override public void onReply(String reply) {
                        if (reply != null && reply.startsWith("PONG\t")) {
                            String[] parts = reply.split("\t");
                            if (parts.length >= 3) {
                                Peer real = upsertPeer(parts[1],
                                        LanUtil.unb64(parts[2]), ip,
                                        LanUtil.TCP_PORT, true);
                                ui.post(new Runnable() {
                                    @Override public void run() {
                                        selectPeer(real);
                                        toast("تم العثور على " + real.name);
                                    }
                                });
                                return;
                            }
                        }
                        ui.post(new Runnable() {
                            @Override public void run() {
                                toast("لم يرد الجهاز — تأكد أن التطبيق مفتوح عنده "
                                        + "وأنكما على نفس الشبكة");
                            }
                        });
                    }
                });
    }

    // ------------------------------------------------------------------ TCP

    private interface LineCallback {
        void onReply(String reply); // null on failure
    }

    private void startTcpServer() {
        Thread server = new Thread(new Runnable() {
            @Override public void run() {
                try {
                    tcpServer = new ServerSocket();
                    tcpServer.setReuseAddress(true);
                    tcpServer.bind(new InetSocketAddress(LanUtil.TCP_PORT));
                    while (alive) {
                        final Socket socket = tcpServer.accept();
                        new Thread(new Runnable() {
                            @Override public void run() { handleTcp(socket); }
                        }).start();
                    }
                } catch (Exception ignored) {}
            }
        }, "qareeb-tcp-server");
        server.start();
    }

    private void handleTcp(Socket socket) {
        String fromIp = socket.getInetAddress().getHostAddress();
        try {
            socket.setSoTimeout(40000);
            BufferedReader reader = new BufferedReader(new InputStreamReader(
                    socket.getInputStream(), StandardCharsets.UTF_8));
            BufferedWriter writer = new BufferedWriter(new OutputStreamWriter(
                    socket.getOutputStream(), StandardCharsets.UTF_8));
            String line = reader.readLine();
            if (line == null) { socket.close(); return; }
            String[] parts = line.split("\t");
            String cmd = parts[0];

            if ("PING".equals(cmd) && parts.length >= 3) {
                upsertPeer(parts[1], LanUtil.unb64(parts[2]), fromIp,
                        LanUtil.TCP_PORT, false);
                writeLine(writer, "PONG\t" + deviceId + "\t" + LanUtil.b64(myName));
                socket.close();
            } else if ("MSG".equals(cmd) && parts.length >= 4) {
                final Peer sender = upsertPeer(parts[1], LanUtil.unb64(parts[2]),
                        fromIp, LanUtil.TCP_PORT, false);
                final String message = LanUtil.unb64(parts[3]);
                writeLine(writer, "ACK");
                socket.close();
                addMessage(sender.id, message, false);
                ui.post(new Runnable() {
                    @Override public void run() {
                        if (!sender.id.equals(selectedPeerId)) {
                            toast("💬 رسالة من " + sender.name);
                            vibrate(120);
                            lastPeerSignature = "";
                            refreshPeersIfChanged();
                        }
                    }
                });
            } else if ("INVITE".equals(cmd) && parts.length >= 4) {
                Peer caller = upsertPeer(parts[1], LanUtil.unb64(parts[2]),
                        fromIp, LanUtil.TCP_PORT, false);
                boolean video = "video".equals(parts[3]);
                if (inCall || dialing || pendingSocket != null) {
                    writeLine(writer, "BUSY");
                    socket.close();
                    return;
                }
                pendingSocket = socket;
                pendingWriter = writer;
                pendingPeer = caller;
                pendingVideo = video;
                ui.post(new Runnable() {
                    @Override public void run() { showIncomingCall(); }
                });
                // Socket stays open until the user answers (dialog/timeout).
            } else if ("CONTROL".equals(cmd) && parts.length >= 3) {
                writeLine(writer, "ACK");
                socket.close();
                final String action = parts[2];
                ui.post(new Runnable() {
                    @Override public void run() {
                        if (!inCall) return;
                        if ("VIDEO_OFF".equals(action)) {
                            remoteImage.setImageBitmap(null);
                            callPlaceholder.setVisibility(View.VISIBLE);
                            toast("أوقف الطرف الآخر الكاميرا");
                        } else if ("VIDEO_ON".equals(action)) {
                            toast("شغّل الطرف الآخر الكاميرا");
                        }
                    }
                });
            } else if ("END".equals(cmd)) {
                writeLine(writer, "ACK");
                socket.close();
                ui.post(new Runnable() {
                    @Override public void run() {
                        if (pendingSocket != null && pendingPeer != null
                                && pendingPeer.ip.equals(fromIp)) {
                            dismissIncoming(false);
                            toast("ألغى المتصل المكالمة");
                        } else if ((inCall || dialing) && callPeer != null
                                && callPeer.ip.equals(fromIp)) {
                            toast("أنهى الطرف الآخر المكالمة");
                            dialing = false;
                            endCall(false);
                        }
                    }
                });
            } else {
                socket.close();
            }
        } catch (Exception ignored) {
            try { socket.close(); } catch (Exception ignored2) {}
        }
    }

    private void writeLine(BufferedWriter writer, String line) throws Exception {
        writer.write(line);
        writer.write("\n");
        writer.flush();
    }

    private void sendLineAsync(final Peer peer, final String line,
                               final LineCallback callback) {
        new Thread(new Runnable() {
            @Override public void run() {
                String reply = null;
                Socket socket = null;
                try {
                    socket = new Socket();
                    socket.connect(new InetSocketAddress(peer.ip, peer.tcpPort), 5000);
                    socket.setSoTimeout(5000);
                    BufferedWriter writer = new BufferedWriter(new OutputStreamWriter(
                            socket.getOutputStream(), StandardCharsets.UTF_8));
                    BufferedReader reader = new BufferedReader(new InputStreamReader(
                            socket.getInputStream(), StandardCharsets.UTF_8));
                    writeLine(writer, line);
                    reply = reader.readLine();
                } catch (Exception ignored) {
                } finally {
                    try { if (socket != null) socket.close(); } catch (Exception ignored) {}
                }
                if (callback != null) callback.onReply(reply);
            }
        }).start();
    }

    private void sendControl(Peer peer, String action) {
        if ("END".equals(action)) {
            sendLineAsync(peer, "END\t" + deviceId, null);
        } else {
            sendLineAsync(peer, "CONTROL\t" + deviceId + "\t" + action, null);
        }
    }

    private void sendMessage() {
        final Peer peer = selectedPeer();
        final String message = messageInput.getText().toString().trim();
        if (peer == null) {
            toast("اختر جهازًا أولًا");
            return;
        }
        if (message.isEmpty()) return;
        messageInput.setText("");
        addMessage(peer.id, message, true);
        sendLineAsync(peer, "MSG\t" + deviceId + "\t" + LanUtil.b64(myName)
                + "\t" + LanUtil.b64(message), new LineCallback() {
            @Override public void onReply(String reply) {
                if (!"ACK".equals(reply)) {
                    ui.post(new Runnable() {
                        @Override public void run() {
                            toast("تعذّر إرسال الرسالة — تأكد أن الجهاز على نفس الشبكة "
                                    + "والتطبيق مفتوح عنده");
                        }
                    });
                }
            }
        });
    }

    // ---------------------------------------------------------------- calls

    private void startOutgoingCall(final boolean video) {
        final Peer peer = selectedPeer();
        if (peer == null) {
            toast("اختر جهازًا أولًا");
            return;
        }
        if (inCall || dialing) return;
        if (!hasPermission(Manifest.permission.RECORD_AUDIO)
                || (video && !hasPermission(Manifest.permission.CAMERA))) {
            requestPermissionsIfNeeded();
            toast("اسمح بالميكروفون" + (video ? " والكاميرا" : "") + " أولًا");
            return;
        }
        dialing = true;
        callPeer = peer;
        videoEnabled = video;
        showCallUi(peer, video ? "جاري الاتصال بالفيديو…" : "جاري الاتصال…");

        new Thread(new Runnable() {
            @Override public void run() {
                String reply = null;
                Socket socket = null;
                try {
                    socket = new Socket();
                    socket.connect(new InetSocketAddress(peer.ip, peer.tcpPort), 5000);
                    socket.setSoTimeout(35000);
                    BufferedWriter writer = new BufferedWriter(new OutputStreamWriter(
                            socket.getOutputStream(), StandardCharsets.UTF_8));
                    BufferedReader reader = new BufferedReader(new InputStreamReader(
                            socket.getInputStream(), StandardCharsets.UTF_8));
                    writeLine(writer, "INVITE\t" + deviceId + "\t"
                            + LanUtil.b64(myName) + "\t" + (video ? "video" : "audio"));
                    reply = reader.readLine();
                } catch (Exception ignored) {
                } finally {
                    try { if (socket != null) socket.close(); } catch (Exception ignored) {}
                }
                final String result = reply;
                ui.post(new Runnable() {
                    @Override public void run() {
                        if (!dialing) return; // user cancelled meanwhile
                        dialing = false;
                        if (result != null && result.startsWith("ACCEPT")) {
                            startMedia(peer, video);
                        } else {
                            hideCallUi();
                            if ("REJECT".equals(result)) toast("رفض الطرف الآخر المكالمة");
                            else if ("BUSY".equals(result)) toast("الجهاز مشغول بمكالمة أخرى");
                            else toast("لا رد — تأكد أن التطبيق مفتوح على الجهاز الآخر "
                                    + "وأنكما على نفس الشبكة");
                        }
                    }
                });
            }
        }).start();
    }

    private void showIncomingCall() {
        if (pendingPeer == null) return;
        vibrate(400);
        try {
            Uri uri = RingtoneManager.getDefaultUri(RingtoneManager.TYPE_RINGTONE);
            ringtone = RingtoneManager.getRingtone(this, uri);
            if (ringtone != null) ringtone.play();
        } catch (Exception ignored) {}

        incomingDialog = new AlertDialog.Builder(this)
                .setTitle(pendingVideo ? "🎥 مكالمة فيديو واردة" : "📞 مكالمة صوتية واردة")
                .setMessage(pendingPeer.name + "  (" + pendingPeer.ip + ")\n"
                        + "اتصال مباشر داخل شبكتك المحلية")
                .setPositiveButton("قبول", new DialogInterface.OnClickListener() {
                    @Override public void onClick(DialogInterface dialog, int which) {
                        acceptIncoming();
                    }
                })
                .setNegativeButton("رفض", new DialogInterface.OnClickListener() {
                    @Override public void onClick(DialogInterface dialog, int which) {
                        dismissIncoming(true);
                    }
                })
                .setCancelable(false)
                .show();

        // Auto-reject if unanswered for 35 seconds.
        final Socket socketAtShow = pendingSocket;
        ui.postDelayed(new Runnable() {
            @Override public void run() {
                if (pendingSocket != null && pendingSocket == socketAtShow) {
                    dismissIncoming(true);
                }
            }
        }, 35000);
    }

    private void acceptIncoming() {
        stopRingtone();
        final Peer caller = pendingPeer;
        final boolean video = pendingVideo;
        if (caller == null) return;
        if (!hasPermission(Manifest.permission.RECORD_AUDIO)
                || (video && !hasPermission(Manifest.permission.CAMERA))) {
            requestPermissionsIfNeeded();
            toast("اسمح بالميكروفون" + (video ? " والكاميرا" : "")
                    + " ثم اطلب من الطرف الآخر إعادة الاتصال");
            dismissIncoming(true);
            return;
        }
        try {
            if (pendingWriter != null) {
                writeLine(pendingWriter, "ACCEPT\t" + deviceId + "\t" + LanUtil.b64(myName));
            }
        } catch (Exception ignored) {}
        closePendingSocket();
        showCallUi(caller, "متصل");
        startMedia(caller, video);
    }

    private void dismissIncoming(boolean sendReject) {
        stopRingtone();
        if (incomingDialog != null) {
            try { incomingDialog.dismiss(); } catch (Exception ignored) {}
            incomingDialog = null;
        }
        if (sendReject && pendingWriter != null) {
            try { writeLine(pendingWriter, "REJECT"); } catch (Exception ignored) {}
        }
        closePendingSocket();
        pendingPeer = null;
    }

    private void closePendingSocket() {
        try { if (pendingSocket != null) pendingSocket.close(); } catch (Exception ignored) {}
        pendingSocket = null;
        pendingWriter = null;
    }

    private void stopRingtone() {
        try { if (ringtone != null && ringtone.isPlaying()) ringtone.stop(); }
        catch (Exception ignored) {}
        ringtone = null;
    }

    private void showCallUi(Peer peer, String status) {
        callAvatar.setText(initial(peer.name));
        callNameText.setText(peer.name);
        callStatusText.setText(status);
        callPlaceholder.setVisibility(View.VISIBLE);
        remoteImage.setImageBitmap(null);
        localPreview.setVisibility(videoEnabled ? View.VISIBLE : View.GONE);
        muteButton.setText("🎙️");
        cameraButton.setText(videoEnabled ? "🎥" : "🚫");
        callOverlay.setVisibility(View.VISIBLE);
    }

    private void hideCallUi() {
        callOverlay.setVisibility(View.GONE);
        remoteImage.setImageBitmap(null);
    }

    private void startMedia(final Peer peer, boolean video) {
        inCall = true;
        callPeer = peer;
        videoEnabled = video;
        callStartedAt = System.currentTimeMillis();
        lastPacketAt = System.currentTimeMillis();
        selectPeer(peer);

        AudioManager am = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
        if (am != null) am.setMode(AudioManager.MODE_IN_COMMUNICATION);
        setSpeaker(video);

        try {
            PowerManager pm = (PowerManager) getSystemService(Context.POWER_SERVICE);
            if (pm != null) {
                wakeLock = pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "qareeb:call");
                wakeLock.acquire(60 * 60 * 1000L);
            }
        } catch (Exception ignored) {}

        audioCall = new AudioCall(peer.ip, new AudioCall.Listener() {
            @Override public void onAudioPacket() {
                lastPacketAt = System.currentTimeMillis();
            }
        });
        audioCall.start();

        videoLink = new VideoLink(peer.ip, new VideoLink.Listener() {
            @Override public void onFrame(final Bitmap bitmap) {
                lastPacketAt = System.currentTimeMillis();
                ui.post(new Runnable() {
                    @Override public void run() {
                        if (!inCall) return;
                        remoteImage.setImageBitmap(bitmap);
                        callPlaceholder.setVisibility(View.GONE);
                    }
                });
            }
            @Override public void onVideoPacket() {
                lastPacketAt = System.currentTimeMillis();
            }
        });
        videoLink.start();

        if (video) startCamera();
        localPreview.setVisibility(video ? View.VISIBLE : View.GONE);
        cameraButton.setText(video ? "🎥" : "🚫");
    }

    private void startCamera() {
        if (cameraStreamer == null) {
            cameraStreamer = new CameraStreamer(this, localPreview,
                    new CameraStreamer.FrameCallback() {
                        @Override public void onJpegFrame(byte[] jpeg, int rotation,
                                                          boolean mirror) {
                            if (videoLink != null && videoEnabled) {
                                videoLink.sendFrame(jpeg, rotation, mirror);
                            }
                        }
                    });
        }
        cameraStreamer.start(true);
    }

    private void toggleCamera() {
        if (!inCall || callPeer == null) return;
        if (!videoEnabled && !hasPermission(Manifest.permission.CAMERA)) {
            requestPermissionsIfNeeded();
            toast("اسمح بالكاميرا أولًا");
            return;
        }
        videoEnabled = !videoEnabled;
        if (videoEnabled) {
            localPreview.setVisibility(View.VISIBLE);
            startCamera();
            sendControl(callPeer, "VIDEO_ON");
        } else {
            if (cameraStreamer != null) cameraStreamer.stop();
            cameraStreamer = null;
            localPreview.setVisibility(View.GONE);
            sendControl(callPeer, "VIDEO_OFF");
        }
        cameraButton.setText(videoEnabled ? "🎥" : "🚫");
    }

    private void setSpeaker(boolean on) {
        speakerOn = on;
        try {
            AudioManager am = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
            if (am != null) am.setSpeakerphoneOn(on);
        } catch (Exception ignored) {}
        if (speakerButton != null) speakerButton.setText(on ? "🔊" : "🔈");
    }

    private void endCall(boolean notifyPeer) {
        if (notifyPeer && callPeer != null && (inCall || dialing)) {
            sendControl(callPeer, "END");
        }
        boolean wasInCall = inCall;
        inCall = false;
        dialing = false;
        if (audioCall != null) { audioCall.stop(); audioCall = null; }
        if (videoLink != null) { videoLink.stop(); videoLink = null; }
        if (cameraStreamer != null) { cameraStreamer.stop(); cameraStreamer = null; }
        try {
            AudioManager am = (AudioManager) getSystemService(Context.AUDIO_SERVICE);
            if (am != null) {
                am.setSpeakerphoneOn(false);
                am.setMode(AudioManager.MODE_NORMAL);
            }
        } catch (Exception ignored) {}
        try { if (wakeLock != null && wakeLock.isHeld()) wakeLock.release(); }
        catch (Exception ignored) {}
        wakeLock = null;
        callPeer = null;
        if (wasInCall || callOverlay != null) hideCallUi();
    }

    // ---------------------------------------------------------- permissions

    private boolean hasPermission(String permission) {
        return checkSelfPermission(permission) == PackageManager.PERMISSION_GRANTED;
    }

    private void requestPermissionsIfNeeded() {
        List<String> needed = new ArrayList<>();
        if (!hasPermission(Manifest.permission.RECORD_AUDIO)) {
            needed.add(Manifest.permission.RECORD_AUDIO);
        }
        if (!hasPermission(Manifest.permission.CAMERA)) {
            needed.add(Manifest.permission.CAMERA);
        }
        if (!needed.isEmpty()) {
            requestPermissions(needed.toArray(new String[0]), 1);
        }
    }

    @Override
    public void onRequestPermissionsResult(int requestCode, String[] permissions,
                                           int[] grantResults) {
        super.onRequestPermissionsResult(requestCode, permissions, grantResults);
        for (int i = 0; i < permissions.length; i++) {
            if (grantResults[i] != PackageManager.PERMISSION_GRANTED) {
                toast("بدون إذن الميكروفون والكاميرا لن تعمل المكالمات");
                return;
            }
        }
    }

    // ----------------------------------------------------------- persistence

    private void saveChats() {
        try {
            JSONObject root = new JSONObject();
            for (Map.Entry<String, List<Msg>> e : chats.entrySet()) {
                JSONArray arr = new JSONArray();
                for (Msg m : e.getValue()) {
                    JSONObject o = new JSONObject();
                    o.put("t", m.text);
                    o.put("mine", m.mine);
                    o.put("time", m.time);
                    arr.put(o);
                }
                root.put(e.getKey(), arr);
            }
            prefs.edit().putString("chats", root.toString()).apply();
        } catch (Exception ignored) {}
    }

    private void loadChats() {
        try {
            String raw = prefs.getString("chats", null);
            if (raw == null) return;
            JSONObject root = new JSONObject(raw);
            JSONArray keys = root.names();
            if (keys == null) return;
            for (int i = 0; i < keys.length(); i++) {
                String peerId = keys.getString(i);
                JSONArray arr = root.getJSONArray(peerId);
                List<Msg> list = new ArrayList<>();
                for (int j = 0; j < arr.length(); j++) {
                    JSONObject o = arr.getJSONObject(j);
                    list.add(new Msg(o.optString("t"), o.optBoolean("mine"),
                            o.optLong("time")));
                }
                chats.put(peerId, list);
            }
        } catch (Exception ignored) {}
    }

    // ----------------------------------------------------------------- misc

    private void toast(final String message) {
        ui.post(new Runnable() {
            @Override public void run() {
                Toast.makeText(MainActivity.this, message, Toast.LENGTH_LONG).show();
            }
        });
    }

    private void vibrate(long ms) {
        try {
            Vibrator v = (Vibrator) getSystemService(Context.VIBRATOR_SERVICE);
            if (v != null) {
                v.vibrate(VibrationEffect.createOneShot(ms,
                        VibrationEffect.DEFAULT_AMPLITUDE));
            }
        } catch (Exception ignored) {}
    }
    package com.king.call;

import android.annotation.SuppressLint;
import android.content.Context;
import android.graphics.ImageFormat;
import android.graphics.Rect;
import android.graphics.SurfaceTexture;
import android.graphics.YuvImage;
import android.hardware.camera2.CameraAccessException;
import android.hardware.camera2.CameraCaptureSession;
import android.hardware.camera2.CameraCharacteristics;
import android.hardware.camera2.CameraDevice;
import android.hardware.camera2.CameraManager;
import android.hardware.camera2.CaptureRequest;
import android.hardware.camera2.params.StreamConfigurationMap;
import android.media.Image;
import android.media.ImageReader;
import android.os.Handler;
import android.os.HandlerThread;
import android.util.Size;
import android.view.Surface;
import android.view.TextureView;
import android.view.WindowManager;

import java.io.ByteArrayOutputStream;
import java.nio.ByteBuffer;
import java.util.Arrays;

/**
 * Camera2 capture: preview into a TextureView, and ~12 fps JPEG frames
 * handed to a callback for UDP transport.
 */
public class CameraStreamer {
    public interface FrameCallback {
        void onJpegFrame(byte[] jpeg, int rotationDegrees, boolean mirror);
    }

    private final Context context;
    private final TextureView preview;
    private final FrameCallback callback;

    private HandlerThread thread;
    private Handler handler;
    private CameraDevice camera;
    private CameraCaptureSession session;
    private ImageReader reader;
    private boolean front = true;
    private boolean running;
    private int sensorOrientation = 90;
    private long lastFrameAt;

    public CameraStreamer(Context context, TextureView preview, FrameCallback callback) {
        this.context = context;
        this.preview = preview;
        this.callback = callback;
    }

    public boolean isFront() { return front; }

    public void start(boolean useFront) {
        front = useFront;
        if (running) {
            reopen();
            return;
        }
        running = true;
        thread = new HandlerThread("qareeb-camera");
        thread.start();
        handler = new Handler(thread.getLooper());
        if (preview.isAvailable()) {
            openCamera();
        } else {
            preview.setSurfaceTextureListener(new TextureView.SurfaceTextureListener() {
                @Override public void onSurfaceTextureAvailable(SurfaceTexture st, int w, int h) {
                    openCamera();
                }
                @Override public void onSurfaceTextureSizeChanged(SurfaceTexture st, int w, int h) {}
                @Override public boolean onSurfaceTextureDestroyed(SurfaceTexture st) { return true; }
                @Override public void onSurfaceTextureUpdated(SurfaceTexture st) {}
            });
        }
    }

    public void switchCamera() {
        front = !front;
        if (running) reopen();
    }

    private void reopen() {
        closeCameraOnly();
        if (handler != null) {
            handler.postDelayed(new Runnable() {
                @Override public void run() { if (running) openCamera(); }
            }, 250);
        }
    }

    @SuppressLint("MissingPermission")
    private void openCamera() {
        try {
            CameraManager manager =
                    (CameraManager) context.getSystemService(Context.CAMERA_SERVICE);
            if (manager == null) return;
            String chosenId = null;
            CameraCharacteristics chosenChars = null;
            int wantedFacing = front ? CameraCharacteristics.LENS_FACING_FRONT
                    : CameraCharacteristics.LENS_FACING_BACK;
            for (String id : manager.getCameraIdList()) {
                CameraCharacteristics chars = manager.getCameraCharacteristics(id);
                Integer facing = chars.get(CameraCharacteristics.LENS_FACING);
                if (chosenId == null) { chosenId = id; chosenChars = chars; }
                if (facing != null && facing == wantedFacing) {
                    chosenId = id;
                    chosenChars = chars;
                    break;
                }
            }
            if (chosenId == null || chosenChars == null) return;
            Integer so = chosenChars.get(CameraCharacteristics.SENSOR_ORIENTATION);
            sensorOrientation = so != null ? so : 90;

            Size size = pickSize(chosenChars);
            reader = ImageReader.newInstance(size.getWidth(), size.getHeight(),
                    ImageFormat.YUV_420_888, 2);
            reader.setOnImageAvailableListener(new ImageReader.OnImageAvailableListener() {
                @Override public void onImageAvailable(ImageReader r) { onImage(r); }
            }, handler);

            manager.openCamera(chosenId, new CameraDevice.StateCallback() {
                @Override public void onOpened(CameraDevice device) {
                    camera = device;
                    createSession();
                }
                @Override public void onDisconnected(CameraDevice device) {
                    device.close();
                    if (camera == device) camera = null;
                }
                @Override public void onError(CameraDevice device, int error) {
                    device.close();
                    if (camera == device) camera = null;
                }
            }, handler);
        } catch (Exception ignored) {}
    }

    private Size pickSize(CameraCharacteristics chars) {
        StreamConfigurationMap map =
                chars.get(CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP);
        if (map == null) return new Size(640, 480);
        Size[] sizes = map.getOutputSizes(ImageFormat.YUV_420_888);
        if (sizes == null || sizes.length == 0) return new Size(640, 480);
        Size best = null;
        for (Size s : sizes) {
            if (s.getWidth() > 640 || s.getHeight() > 640) continue;
            if (best == null || s.getWidth() * s.getHeight()
                    > best.getWidth() * best.getHeight()) {
                best = s;
            }
        }
        return best != null ? best : sizes[sizes.length - 1];
    }

    private void createSession() {
        try {
            SurfaceTexture texture = preview.getSurfaceTexture();
            if (texture == null || camera == null || reader == null) return;
            texture.setDefaultBufferSize(640, 480);
            Surface previewSurface = new Surface(texture);
            final Surface readerSurface = reader.getSurface();
            camera.createCaptureSession(Arrays.asList(previewSurface, readerSurface),
                    new CameraCaptureSession.StateCallback() {
                        @Override public void onConfigured(CameraCaptureSession s) {
                            session = s;
                            try {
                                CaptureRequest.Builder builder = camera.createCaptureRequest(
                                        CameraDevice.TEMPLATE_PREVIEW);
                                builder.addTarget(previewSurface);
                                builder.addTarget(readerSurface);
                                builder.set(CaptureRequest.CONTROL_AF_MODE,
                                        CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_VIDEO);
                                builder.set(CaptureRequest.CONTROL_AE_MODE,
                                        CaptureRequest.CONTROL_AE_MODE_ON);
                                s.setRepeatingRequest(builder.build(), null, handler);
                            } catch (Exception ignored) {}
                        }
                        @Override public void onConfigureFailed(CameraCaptureSession s) {}
                    }, handler);
        } catch (Exception ignored) {}
    }

    private void onImage(ImageReader r) {
        Image image = null;
        try {
            image = r.acquireLatestImage();
            if (image == null) return;
            long now = System.currentTimeMillis();
            if (now - lastFrameAt < 80) return; // ~12 fps
            lastFrameAt = now;

            byte[] nv21 = yuv420ToNv21(image);
            YuvImage yuv = new YuvImage(nv21, ImageFormat.NV21,
                    image.getWidth(), image.getHeight(), null);
            ByteArrayOutputStream out = new ByteArrayOutputStream();
            yuv.compressToJpeg(new Rect(0, 0, image.getWidth(), image.getHeight()),
                    52, out);
            if (callback != null) {
                callback.onJpegFrame(out.toByteArray(), rotationDegrees(), front);
            }
        } catch (Exception ignored) {
        } finally {
            if (image != null) image.close();
        }
    }

    private int rotationDegrees() {
        int device = 0;
        try {
            WindowManager wm =
                    (WindowManager) context.getSystemService(Context.WINDOW_SERVICE);
            if (wm != null) {
                int rot = wm.getDefaultDisplay().getRotation();
                if (rot == Surface.ROTATION_90) device = 90;
                else if (rot == Surface.ROTATION_180) device = 180;
                else if (rot == Surface.ROTATION_270) device = 270;
            }
        } catch (Exception ignored) {}
        if (front) return (sensorOrientation + device) % 360;
        return (sensorOrientation - device + 360) % 360;
    }

    private static byte[] yuv420ToNv21(Image image) {
        int width = image.getWidth();
        int height = image.getHeight();
        int ySize = width * height;
        byte[] nv21 = new byte[ySize + ySize / 2];
        Image.Plane[] planes = image.getPlanes();

        ByteBuffer yBuffer = planes[0].getBuffer();
        int yRowStride = planes[0].getRowStride();
        for (int row = 0; row < height; row++) {
            yBuffer.position(row * yRowStride);
            yBuffer.get(nv21, row * width, width);
        }

        ByteBuffer uBuffer = planes[1].getBuffer();
        ByteBuffer vBuffer = planes[2].getBuffer();
        int uRowStride = planes[1].getRowStride();
        int vRowStride = planes[2].getRowStride();
        int uPixelStride = planes[1].getPixelStride();
        int vPixelStride = planes[2].getPixelStride();
        int pos = ySize;
        for (int row = 0; row < height / 2; row++) {
            for (int col = 0; col < width / 2; col++) {
                nv21[pos++] = vBuffer.get(row * vRowStride + col * vPixelStride);
                nv21[pos++] = uBuffer.get(row * uRowStride + col * uPixelStride);
            }
        }
        return nv21;
    }

    private void closeCameraOnly() {
        try { if (session != null) session.close(); } catch (Exception ignored) {}
        session = null;
        try { if (camera != null) camera.close(); } catch (Exception ignored) {}
        camera = null;
        try { if (reader != null) reader.close(); } catch (Exception ignored) {}
        reader = null;
    }

    public void stop() {
        running = false;
        closeCameraOnly();
        if (thread != null) {
            thread.quitSafely();
            thread = null;
            handler = null;
        }
    }
}
}
package com.king.call;

import android.annotation.SuppressLint;
import android.media.AudioAttributes;
import android.media.AudioFormat;
import android.media.AudioRecord;
import android.media.AudioTrack;
import android.media.MediaRecorder;
import android.media.audiofx.AcousticEchoCanceler;
import android.media.audiofx.AutomaticGainControl;
import android.media.audiofx.NoiseSuppressor;

import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.nio.ByteBuffer;

/**
 * Raw PCM voice over UDP on the LAN: 16 kHz mono 16-bit, 20 ms frames.
 * Uncompressed is ~256 kbit/s, trivial for a local network, and keeps
 * latency as low as possible with no codec dependency.
 */
public class AudioCall {
    private static final int SAMPLE_RATE = 16000;
    private static final int FRAME_SAMPLES = 320; // 20 ms
    private static final short MAGIC = 0x5141;    // "QA"

    public interface Listener {
        void onAudioPacket();
    }

    private final String peerIp;
    private final Listener listener;
    private volatile boolean running;
    private volatile boolean muted;
    private Thread sendThread;
    private Thread recvThread;
    private DatagramSocket sendSocket;
    private DatagramSocket recvSocket;
    private AudioRecord recorder;
    private AudioTrack track;

    public AudioCall(String peerIp, Listener listener) {
        this.peerIp = peerIp;
        this.listener = listener;
    }

    public void setMuted(boolean muted) { this.muted = muted; }
    public boolean isMuted() { return muted; }

    @SuppressLint("MissingPermission")
    public void start() {
        if (running) return;
        running = true;

        recvThread = new Thread(new Runnable() {
            @Override public void run() { receiveLoop(); }
        }, "qareeb-audio-recv");
        recvThread.start();

        sendThread = new Thread(new Runnable() {
            @Override public void run() { sendLoop(); }
        }, "qareeb-audio-send");
        sendThread.start();
    }

    private void sendLoop() {
        int minBuf = AudioRecord.getMinBufferSize(SAMPLE_RATE,
                AudioFormat.CHANNEL_IN_MONO, AudioFormat.ENCODING_PCM_16BIT);
        try {
            recorder = new AudioRecord(MediaRecorder.AudioSource.VOICE_COMMUNICATION,
                    SAMPLE_RATE, AudioFormat.CHANNEL_IN_MONO,
                    AudioFormat.ENCODING_PCM_16BIT, Math.max(minBuf, FRAME_SAMPLES * 8));
            if (recorder.getState() != AudioRecord.STATE_INITIALIZED) {
                recorder.release();
                recorder = new AudioRecord(MediaRecorder.AudioSource.MIC,
                        SAMPLE_RATE, AudioFormat.CHANNEL_IN_MONO,
                        AudioFormat.ENCODING_PCM_16BIT, Math.max(minBuf, FRAME_SAMPLES * 8));
            }
            enableEffects(recorder.getAudioSessionId());
            sendSocket = new DatagramSocket();
            InetAddress target = InetAddress.getByName(peerIp);
            recorder.startRecording();

            byte[] pcm = new byte[FRAME_SAMPLES * 2];
            byte[] packet = new byte[6 + pcm.length];
            int seq = 0;
            while (running) {
                int read = 0;
                while (running && read < pcm.length) {
                    int n = recorder.read(pcm, read, pcm.length - read);
                    if (n <= 0) break;
                    read += n;
                }
                if (!running || read <= 0) break;
                if (muted) {
                    java.util.Arrays.fill(pcm, (byte) 0);
                }
                ByteBuffer.wrap(packet).putShort(MAGIC).putInt(seq++);
                System.arraycopy(pcm, 0, packet, 6, read);
                sendSocket.send(new DatagramPacket(packet, 6 + read,
                        target, LanUtil.AUDIO_PORT));
            }
        } catch (Exception ignored) {
        } finally {
            try { if (recorder != null) { recorder.stop(); recorder.release(); } }
            catch (Exception ignored) {}
            recorder = null;
            if (sendSocket != null) sendSocket.close();
        }
    }

    private void receiveLoop() {
        try {
            recvSocket = new DatagramSocket(LanUtil.AUDIO_PORT);
            recvSocket.setReceiveBufferSize(256 * 1024);

            int minBuf = AudioTrack.getMinBufferSize(SAMPLE_RATE,
                    AudioFormat.CHANNEL_OUT_MONO, AudioFormat.ENCODING_PCM_16BIT);
            track = new AudioTrack.Builder()
                    .setAudioAttributes(new AudioAttributes.Builder()
                            .setUsage(AudioAttributes.USAGE_VOICE_COMMUNICATION)
                            .setContentType(AudioAttributes.CONTENT_TYPE_SPEECH)
                            .build())
                    .setAudioFormat(new AudioFormat.Builder()
                            .setSampleRate(SAMPLE_RATE)
                            .setEncoding(AudioFormat.ENCODING_PCM_16BIT)
                            .setChannelMask(AudioFormat.CHANNEL_OUT_MONO)
                            .build())
                    .setBufferSizeInBytes(Math.max(minBuf, FRAME_SAMPLES * 2 * 6))
                    .setTransferMode(AudioTrack.MODE_STREAM)
                    .build();
            track.play();

            byte[] buf = new byte[2048];
            int lastSeq = -1;
            while (running) {
                DatagramPacket p = new DatagramPacket(buf, buf.length);
                recvSocket.receive(p);
                if (!peerIp.equals(p.getAddress().getHostAddress())) continue;
                if (p.getLength() <= 6) continue;
                ByteBuffer bb = ByteBuffer.wrap(buf, 0, p.getLength());
                if (bb.getShort() != MAGIC) continue;
                int seq = bb.getInt();
                if (lastSeq >= 0 && seq <= lastSeq && seq > lastSeq - 1000) continue;
                lastSeq = seq;
                if (listener != null) listener.onAudioPacket();
                track.write(buf, 6, p.getLength() - 6);
            }
        } catch (Exception ignored) {
        } finally {
            try { if (track != null) { track.stop(); track.release(); } }
            catch (Exception ignored) {}
            track = null;
            if (recvSocket != null) recvSocket.close();
        }
    }

    private void enableEffects(int sessionId) {
        try {
            if (AcousticEchoCanceler.isAvailable()) {
                AcousticEchoCanceler fx = AcousticEchoCanceler.create(sessionId);
                if (fx != null) fx.setEnabled(true);
            }
            if (NoiseSuppressor.isAvailable()) {
                NoiseSuppressor fx = NoiseSuppressor.create(sessionId);
                if (fx != null) fx.setEnabled(true);
            }
            if (AutomaticGainControl.isAvailable()) {
                AutomaticGainControl fx = AutomaticGainControl.create(sessionId);
                if (fx != null) fx.setEnabled(true);
            }
        } catch (Exception ignored) {}
    }

    public void stop() {
        running = false;
        if (sendSocket != null) sendSocket.close();
        if (recvSocket != null) recvSocket.close();
        try { if (recorder != null) recorder.stop(); } catch (Exception ignored) {}
        try { if (track != null) track.stop(); } catch (Exception ignored) {}
    }
}
package com.king.call;

import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Matrix;

import java.net.DatagramPacket;
import java.net.DatagramSocket;
import java.net.InetAddress;
import java.nio.ByteBuffer;
import java.util.HashMap;
import java.util.Map;

/**
 * Video as a stream of JPEG frames over UDP, fragmented to fit one
 * datagram each. A lost packet only drops that frame, so the picture
 * recovers instantly — ideal behaviour on a LAN.
 */
public class VideoLink {
    private static final short MAGIC = 0x5156; // "QV"
    private static final int HEADER = 11;      // magic, frameId, chunk, count, rotation
    private static final int MAX_PAYLOAD = 1100;

    public interface Listener {
        void onFrame(Bitmap bitmap);
        void onVideoPacket();
    }

    private final String peerIp;
    private final Listener listener;
    private volatile boolean running;
    private DatagramSocket sendSocket;
    private DatagramSocket recvSocket;
    private InetAddress target;
    private int frameId;

    public VideoLink(String peerIp, Listener listener) {
        this.peerIp = peerIp;
        this.listener = listener;
    }

    public void start() {
        if (running) return;
        running = true;
        try {
            sendSocket = new DatagramSocket();
            target = InetAddress.getByName(peerIp);
        } catch (Exception ignored) {}
        Thread t = new Thread(new Runnable() {
            @Override public void run() { receiveLoop(); }
        }, "qareeb-video-recv");
        t.start();
    }

    /** Called from the camera thread. rotationDegrees: 0/90/180/270. */
    public void sendFrame(byte[] jpeg, int rotationDegrees, boolean mirror) {
        if (!running || sendSocket == null || jpeg == null || jpeg.length == 0) return;
        int chunks = (jpeg.length + MAX_PAYLOAD - 1) / MAX_PAYLOAD;
        if (chunks > 200) return; // absurdly large frame, drop it
        int id = ++frameId;
        int rotCode = ((rotationDegrees % 360) + 360) % 360 / 90;
        if (mirror) rotCode |= 0x10;
        try {
            for (int i = 0; i < chunks; i++) {
                int off = i * MAX_PAYLOAD;
                int len = Math.min(MAX_PAYLOAD, jpeg.length - off);
                byte[] packet = new byte[HEADER + len];
                ByteBuffer bb = ByteBuffer.wrap(packet);
                bb.putShort(MAGIC).putInt(id)
                        .putShort((short) i).putShort((short) chunks)
                        .put((byte) rotCode);
                System.arraycopy(jpeg, off, packet, HEADER, len);
                sendSocket.send(new DatagramPacket(packet, packet.length,
                        target, LanUtil.VIDEO_PORT));
            }
        } catch (Exception ignored) {}
    }

    private static class Partial {
        byte[][] chunks;
        int received;
        long startedAt = System.currentTimeMillis();
        int rotCode;
    }

    private void receiveLoop() {
        Map<Integer, Partial> partials = new HashMap<>();
        int lastCompleted = -1;
        try {
            recvSocket = new DatagramSocket(LanUtil.VIDEO_PORT);
            recvSocket.setReceiveBufferSize(1024 * 1024);
            byte[] buf = new byte[2048];
            while (running) {
                DatagramPacket p = new DatagramPacket(buf, buf.length);
                recvSocket.receive(p);
                if (!peerIp.equals(p.getAddress().getHostAddress())) continue;
                if (p.getLength() <= HEADER) continue;
                ByteBuffer bb = ByteBuffer.wrap(buf, 0, p.getLength());
                if (bb.getShort() != MAGIC) continue;
                int id = bb.getInt();
                int chunk = bb.getShort() & 0xffff;
                int count = bb.getShort() & 0xffff;
                int rotCode = bb.get() & 0xff;
                if (count == 0 || count > 200 || chunk >= count) continue;
                if (id <= lastCompleted) continue;
                if (listener != null) listener.onVideoPacket();

                Partial part = partials.get(id);
                if (part == null) {
                    part = new Partial();
                    part.chunks = new byte[count][];
                    part.rotCode = rotCode;
                    partials.put(id, part);
                }
                if (part.chunks.length != count) continue;
                if (part.chunks[chunk] == null) {
                    int len = p.getLength() - HEADER;
                    byte[] copy = new byte[len];
                    System.arraycopy(buf, HEADER, copy, 0, len);
                    part.chunks[chunk] = copy;
                    part.received++;
                }

                // Drop stale partial frames so memory stays bounded.
                long now = System.currentTimeMillis();
                java.util.Iterator<Map.Entry<Integer, Partial>> it =
                        partials.entrySet().iterator();
                while (it.hasNext()) {
                    Map.Entry<Integer, Partial> e = it.next();
                    if (e.getKey() < id - 3 || now - e.getValue().startedAt > 1500) {
                        if (e.getKey() != id) it.remove();
                    }
                }

                if (part.received == count) {
                    partials.remove(id);
                    lastCompleted = id;
                    int total = 0;
                    for (byte[] c : part.chunks) total += c.length;
                    byte[] jpeg = new byte[total];
                    int off = 0;
                    for (byte[] c : part.chunks) {
                        System.arraycopy(c, 0, jpeg, off, c.length);
                        off += c.length;
                    }
                    Bitmap bmp = BitmapFactory.decodeByteArray(jpeg, 0, jpeg.length);
                    if (bmp == null) continue;
                    int rotation = (part.rotCode & 0x0f) * 90;
                    boolean mirror = (part.rotCode & 0x10) != 0;
                    if (rotation != 0 || mirror) {
                        Matrix m = new Matrix();
                        if (mirror) m.postScale(-1f, 1f);
                        if (rotation != 0) m.postRotate(rotation);
                        try {
                            Bitmap rotated = Bitmap.createBitmap(
                                    bmp, 0, 0, bmp.getWidth(), bmp.getHeight(), m, true);
                            if (rotated != bmp) bmp.recycle();
                            bmp = rotated;
                        } catch (Exception ignored) {}
                    }
                    if (listener != null) listener.onFrame(bmp);
                }
            }
        } catch (Exception ignored) {
        } finally {
            if (recvSocket != null) recvSocket.close();
        }
    }

    public void stop() {
        running = false;
        if (sendSocket != null) sendSocket.close();
        if (recvSocket != null) recvSocket.close();
    }package com.king.call;

import android.util.Base64;

import java.net.Inet4Address;
import java.net.InetAddress;
import java.net.InterfaceAddress;
import java.net.NetworkInterface;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;

public final class LanUtil {
    public static final int DISCOVERY_PORT = 45454;
    public static final int TCP_PORT = 45455;
    public static final int AUDIO_PORT = 45456;
    public static final int VIDEO_PORT = 45457;

    private LanUtil() {}

    public static String b64(String s) {
        return Base64.encodeToString(s.getBytes(StandardCharsets.UTF_8),
                Base64.NO_WRAP | Base64.URL_SAFE);
    }

    public static String unb64(String s) {
        try {
            return new String(Base64.decode(s, Base64.NO_WRAP | Base64.URL_SAFE),
                    StandardCharsets.UTF_8);
        } catch (Exception e) {
            return s;
        }
    }

    /** Best local IPv4 address (prefers wlan / private ranges), or null. */
    public static String localIp() {
        String fallback = null;
        try {
            List<NetworkInterface> ifaces =
                    Collections.list(NetworkInterface.getNetworkInterfaces());
            for (NetworkInterface ni : ifaces) {
                if (!ni.isUp() || ni.isLoopback()) continue;
                for (InetAddress addr : Collections.list(ni.getInetAddresses())) {
                    if (!(addr instanceof Inet4Address)) continue;
                    String ip = addr.getHostAddress();
                    if (ip == null || ip.startsWith("169.254.")) continue;
                    if (ni.getName().startsWith("wlan") || isPrivate(ip)) return ip;
                    if (fallback == null) fallback = ip;
                }
            }
        } catch (Exception ignored) {}
        return fallback;
    }

    public static boolean isPrivate(String ip) {
        return ip.startsWith("192.168.") || ip.startsWith("10.")
                || ip.matches("172\\.(1[6-9]|2[0-9]|3[01])\\..*");
    }

    /** Broadcast addresses of every up IPv4 interface, plus the global one. */
    public static List<InetAddress> broadcastAddresses() {
        List<InetAddress> out = new ArrayList<>();
        try {
            out.add(InetAddress.getByName("255.255.255.255"));
            for (NetworkInterface ni :
                    Collections.list(NetworkInterface.getNetworkInterfaces())) {
                if (!ni.isUp() || ni.isLoopback()) continue;
                for (InterfaceAddress ia : ni.getInterfaceAddresses()) {
                    InetAddress b = ia.getBroadcast();
                    if (b instanceof Inet4Address && !out.contains(b)) out.add(b);
                }
            }
        } catch (Exception ignored) {}
        return out;
    }

    public static boolean isValidIpv4(String s) {
        if (s == null) return false;
        String[] parts = s.trim().split("\\.");
        if (parts.length != 4) return false;
        for (String p : parts) {
            try {
                int v = Integer.parseInt(p);
                if (v < 0 || v > 255 || p.isEmpty() || p.length() > 3) return false;
            } catch (NumberFormatException e) {
                return false;
            }
        }
        return true;
    }
}package com.king.call;

public class Peer {
    public String id;
    public String name;
    public String ip;
    public int tcpPort;
    public long lastSeen;
    public boolean manual;

    public Peer(String id, String name, String ip, int tcpPort) {
        this.id = id;
        this.name = name;
        this.ip = ip;
        this.tcpPort = tcpPort;
        this.lastSeen = System.currentTimeMillis();
    }
}<uses-permission android:name="android.permission.INTERNET" />
<uses-permission android:name="android.permission.ACCESS_NETWORK_STATE" />
<uses-permission android:name="android.permission.ACCESS_WIFI_STATE" />
<uses-permission android:name="android.permission.CHANGE_WIFI_MULTICAST_STATE" />
<uses-permission android:name="android.permission.RECORD_AUDIO" />
<uses-permission android:name="android.permission.CAMERA" />
<uses-permission android:name="android.permission.MODIFY_AUDIO_SETTINGS" />
<uses-permission android:name="android.permission.VIBRATE" />
<uses-permission android:name="android.permission.WAKE_LOCK" />

}