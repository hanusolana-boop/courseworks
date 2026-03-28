using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Windows;
using System.Windows.Controls;
using System.Windows.Input;
using System.Windows.Media;
using System.Windows.Media.Animation;
using System.Windows.Media.Effects;
using System.Windows.Shapes;
using System.Windows.Threading;

namespace courseworks
{
    public partial class MainWindow : Window
    {
        private DispatcherTimer gameLoop;
        private DateTime startTime;
        private Random rnd = new Random(Guid.NewGuid().GetHashCode());
        private bool upPressed, downPressed, leftPressed, rightPressed, shootPressed;
        private const double BaseMoveSpeed = 6;
        private double moveSpeedMultiplier = 1.0;
        private const double ProjectileSpeed = 10;
        private Player player; // Single unified player (replaces bluePlayer/greenPlayer split)
        private double lastFootprintTime = 0; // Time-based footprint creation
        private double[] footprintFadeTimes = { 6, 10, 14, 18, 22, 30 }; // seconds per tier (1-6)
        private List<Footprint> footprints = new List<Footprint>();
        private int footprintIdCounter = 0;
        private Border enemyTrackerPanel;
        private StackPanel enemyTrackerContent;
        private List<Enemy> enemies = new List<Enemy>();
        private double enemySpeed = 4.0;
        private double enemyShootCooldown;
        private const double EnemyShootInterval = 1.0;
        private const double EnemyMinDistance = 180;
        private List<RoomLabel> roomLabels = new List<RoomLabel>();
        private List<TextBlock> minimapRoomLabels = new List<TextBlock>();
        private int minimapRefreshTicker = 0;
        private List<Rectangle> roomVisuals = new List<Rectangle>();
        private List<Rectangle> roomBlockingWalls = new List<Rectangle>();
        private List<Line> gridLines = new List<Line>();
        private List<Rectangle> obstacles = new List<Rectangle>();
        private List<Projectile> projectiles = new List<Projectile>();
        private Rectangle worldBorder;
        private const int WorldSize = 2500;
        // Powerups removed (keys/doors + seeker/defender replaces this system)
        private List<PowerUp> powerups = new List<PowerUp>();
        private const int NumPowerups = 0;
        private const double PowerupPickupDistance = 0;
        private const double PowerupDescriptionDistance = 0;
        private List<EnemySpawner> enemySpawners = new List<EnemySpawner>();
        private double mouseX, mouseY;
        private double zoomLevel = 1.0;
        private const double MinZoom = 0.03;
        private const double MaxZoom = 4.0;
        private const double ZoomSpeed = 0.1;
        private double cameraOffsetX = 0, cameraOffsetY = 0;
        private bool noclipEnabled = false;
        private Slider speedSlider;
        private CheckBox noclipCheckBox;
        private bool isPanning = false;
        private Point panLastPoint;
        private bool hasDraggedPan = false;
        private double playerWorldX = 0, playerWorldY = 0;
        private Rectangle minimapBorder;
        private Canvas minimapCanvas;
        private Rectangle minimapBlue, minimapGreen;
        private List<Rectangle> minimapEnemies = new List<Rectangle>();
        private TextBlock floorLabel;
        private const double MinimapSize = 180;
        private double minimapScale = 0.036;
        private Button controlToggleButton;
        private Border healthDisplayBorder;
        private StackPanel healthDisplayPanel;
        private List<Portal> portals = new List<Portal>();
        private List<Elevator> elevators = new List<Elevator>();
        private int currentFloor = 0;
        private List<Rectangle> secondFloorObstacles = new List<Rectangle>();
        private bool footstepsVisible = true;
        private int unlockedKeysCount = 0;
        private Border progressBarBorder;
        private Rectangle progressBarFill;
        private CheckBox footstepToggleCheckBox;
        private Border pathfindingConfirmDialog;
        private bool pathLocked = false;
        private List<(int x, int y)> lockedPath = new List<(int x, int y)>();
        private Dictionary<Enemy, double> enemyLastX = new Dictionary<Enemy, double>();
        private Dictionary<Enemy, double> enemyLastY = new Dictionary<Enemy, double>();
        private Dictionary<Enemy, int> enemyStuckCounter = new Dictionary<Enemy, int>();
        private List<Line> minimapWalls = new List<Line>();
        private Dictionary<Enemy, List<Line>> circlingVisuals = new Dictionary<Enemy, List<Line>>();

        private Border elevatorDialogue;
        private bool elevatorDialogueActive = false;
        private Elevator currentElevator;
        private Border pathfindingPanel;
        private bool exitPortalSpawned = false;
        private int desiredSpawnerCount = MazeSpawnerRoomCount;
        private LockedDoor nearbyDoorForUnlock = null;
        private TextBlock unlockPrompt;
        private Border dialogueMessageBox;
        private TextBlock dialogueText;

        // ==========================================================
        // Procedural single-floor maze generation
        // ==========================================================
        // Wider corridors + less complexity:
        // - larger cell size (corridor width ~ cellSize - wallThickness)
        // - fewer cells overall (fewer corridors)
        private const int MazeCols = 35;
        private const int MazeRows = 35;
        private const double MazeCellSize = 320;         // ~4x larger corridors vs old 80px cells
        private const double MazeWallThickness = 40;     // keep walls thick but not choking corridors
        private const int MazeRoomCount = 30;            // more rooms across the larger maze
        private const int MazeRoomMinSize = 3;          // room size in cells
        private const int MazeRoomMaxSize = 10;         // room size in cells
        private const int MazeDoorMin = 1;              // door openings per room
        private const int MazeDoorMax = 2;
        private const int MazeSpawnerRoomCount = 7;     // align with 7 key/door progression

        private double mazeOriginCanvasX, mazeOriginCanvasY; // top-left of maze grid (canvas coords)
        private int mazeEntryCellX, mazeEntryCellY;
        private int mazeExitCellX, mazeExitCellY;
        private double mazeEntryWorldX, mazeEntryWorldY;     // entry center in your "world coords" (relative to 400,225)
        private double mazeExitWorldX, mazeExitWorldY;
        private (int x, int y)[] mazeEntryCells = Array.Empty<(int x, int y)>();

        private MazeCell[,] mazeCells;
        private int[,] mazeDistFromPrimaryEntry;

        private sealed class MazeCell
        {
            public bool North = true;
            public bool South = true;
            public bool East = true;
            public bool West = true;
        }

        private void AnimateDoorOpen(LockedDoor door)
        {
            if (door == null || door.shape == null) return;
            try
            {
                door.shape.RenderTransformOrigin = new Point(0.5, 0.5);
                var rt = new RotateTransform(0);
                door.shape.RenderTransform = rt;

                var anim = new DoubleAnimation(0, 90, new Duration(TimeSpan.FromMilliseconds(400))) { FillBehavior = FillBehavior.HoldEnd };
                anim.Completed += (s, e) =>
                {
                    door.shape.Visibility = Visibility.Hidden;
                };

                rt.BeginAnimation(RotateTransform.AngleProperty, anim);
            }
            catch { }
        }

        private void ShowMainMenu()
        {
            // Centered main menu before game starts
            Border menu = new Border
            {
                Width = 520,
                Height = 320,
                Background = new SolidColorBrush(Color.FromArgb(240, 12, 12, 18)),
                BorderBrush = Brushes.Cyan,
                BorderThickness = new Thickness(3),
                CornerRadius = new CornerRadius(8)
            };
            StackPanel sp = new StackPanel { Margin = new Thickness(14) };
            TextBlock title = new TextBlock { Text = "MAZE SEEKER", Foreground = Brushes.Cyan, FontFamily = new FontFamily("Consolas"), FontSize = 28, FontWeight = FontWeights.Bold };
            sp.Children.Add(title);

            // Controls for spawners and enemy speed
            TextBlock spLabel = new TextBlock { Text = "Enemy Spawners:", Foreground = Brushes.White, Margin = new Thickness(0, 12, 0, 0) };
            sp.Children.Add(spLabel);
            Slider spSlider = new Slider { Minimum = 1, Maximum = 12, Value = desiredSpawnerCount, Width = 400 };
            spSlider.ValueChanged += (s, e) => desiredSpawnerCount = (int)spSlider.Value;
            sp.Children.Add(spSlider);

            TextBlock speedLabel = new TextBlock { Text = "Enemy Speed:", Foreground = Brushes.White, Margin = new Thickness(0, 8, 0, 0) };
            sp.Children.Add(speedLabel);
            Slider speedSl = new Slider { Minimum = 1.5, Maximum = 8.0, Value = enemySpeed, Width = 400 };
            speedSl.ValueChanged += (s, e) => enemySpeed = speedSl.Value;
            sp.Children.Add(speedSl);

            Button startBtn = new Button { Content = "START GAME", Width = 220, Height = 44, Margin = new Thickness(0, 16, 0, 0), Background = Brushes.LimeGreen };
            startBtn.Click += (s, e) => { OverlayCanvas.Children.Remove(menu); StartMazeGenerationPreview(); };
            sp.Children.Add(startBtn);

            Button backlogBtn = new Button { Content = "BACKLOG DATA", Width = 220, Height = 36, Margin = new Thickness(0, 8, 0, 0), Background = Brushes.Gray };
            sp.Children.Add(backlogBtn);

            menu.Child = sp;
            OverlayCanvas.Children.Add(menu);

            void PositionMenu()
            {
                Canvas.SetLeft(menu, Math.Max(0, (OverlayCanvas.ActualWidth - menu.Width) / 2));
                Canvas.SetTop(menu, Math.Max(0, (OverlayCanvas.ActualHeight - menu.Height) / 2));
            }

            // If the canvas hasn't been measured yet, wait for SizeChanged to position it once.
            if (OverlayCanvas.ActualWidth <= 0 || OverlayCanvas.ActualHeight <= 0)
            {
                SizeChangedEventHandler handler = null;
                handler = (s, e) =>
                {
                    PositionMenu();
                    OverlayCanvas.SizeChanged -= handler;
                };
                OverlayCanvas.SizeChanged += handler;
            }
            else
            {
                PositionMenu();
            }
        }

        private void StartMazeGenerationPreview()
        {
            // show the existing preview that animates the maze then calls StartLoop
            ShowMazeGenerationPreview();
        }

        private sealed class MazeRoom
        {
            public int X, Y, W, H; // in cell coords
            public int CenterCellX, CenterCellY;
            public double CenterCanvasX, CenterCanvasY; // in canvas coords
            public bool IsSpawner;
        }

        private readonly List<MazeRoom> generatedRooms = new List<MazeRoom>();
        private readonly List<MazeRoom> spawnerRooms = new List<MazeRoom>();

        // ==========================================================
        // Seeker/Defender + Keys/Doors
        // ==========================================================
        private const int NumKeys = 7;
        private readonly List<KeyItem> keys = new List<KeyItem>();
        private readonly List<LockedDoor> lockedDoors = new List<LockedDoor>();
        private int seekerHeldKeyId = -1; // inventory slot: one key
        private bool seekerHasTool = false; // inventory slot: one tool (reserved)

        private sealed class KeyItem
        {
            public int id;
            public Brush color;
            public double worldX, worldY;
            public Ellipse shape;
            public bool pickedUp;
        }

        private sealed class LockedDoor
        {
            public int id;
            public Brush color;
            public double worldX, worldY;
            public Rectangle shape;
            public bool unlocked;
        }

        // Objective arrow (seeker guidance)
        private Polygon objectiveArrow;
        private int currentObjectiveIndex = 0; // door/key progression 0..6

        // Pathfinding cheats UI + visuals
        private Button pathfindingButton;
        private DispatcherTimer pathfindingTimer;
        private readonly List<Shape> pathfindingVisuals = new List<Shape>();
        private readonly List<Shape> permanentPathVisuals = new List<Shape>();
        private readonly Dictionary<string, List<Shape>> edgeVisuals = new Dictionary<string, List<Shape>>();
        private readonly Queue<(Shape shape, double fade)> fadeQueue = new Queue<(Shape shape, double fade)>();
        private HashSet<int> pfVisited;
        private Stack<(int x, int y)> pfStack;
        private (int x, int y) pfStart, pfGoal = (-1, -1);
        private bool pfRunning;
        private bool pfPathFound;
        private bool pathfindingCheatEnabled = false;
        private (int x, int y) pfLastStartCell;

        // Enemy Dijkstra overlay
        private Button enemyDijkstraButton;
        private bool enemyDijkstraEnabled = false;
        private double enemyDijkstraElapsed = 0;
        private readonly Dictionary<Enemy, int> enemyRouteDistance = new Dictionary<Enemy, int>();
        private readonly Dictionary<Enemy, TextBlock> enemyDistanceLabels = new Dictionary<Enemy, TextBlock>();
        private readonly HashSet<Enemy> nearestEnemies = new HashSet<Enemy>();
        private readonly List<Shape> nearestEnemyRouteVisuals = new List<Shape>();
        private readonly List<(int x, int y)> nearestEnemyRouteCells = new List<(int x, int y)>();

        // Store room cell coordinates for pathfinding
        private readonly List<(int x, int y)> roomCellCoordinates = new List<(int x, int y)>();

        // Player role headers
        private TextBlock seekerHeader;
        private TextBlock defenderHeader;

        // Weapon pickups (room-only)
        private readonly List<WeaponPickup> weaponPickups = new List<WeaponPickup>();
        private TextBlock keyStatusText;
        private const int LockedRoomCount = 7;
        private int discoveredFlashTicks = 0;
        private Border discoveredFlashOverlay;
        private TextBlock discoveredMessage;

        // Startup maze preview overlay
        private Border mazePreviewOverlay;
        private Canvas mazePreviewCanvas;
        private DispatcherTimer mazePreviewTimer;
        private readonly List<Line> mazePreviewLines = new List<Line>();
        private int mazePreviewStep = 0;

        public MainWindow()
        {
            InitializeComponent();
            Focusable = true;
            Focus();
            startTime = DateTime.Now;
            CreateWorldBorder();
            CreatePlayers();
            CreateDungeonLayout();
            CreateRoomLabels();
            CreateKeysAndLockedDoors();
            CreateEnemySpawners();
            CreatePortals();
            CreateElevators();
            CreateMiniMap();
            CreateEnemyTrackerPanel();
            CreateEnemies();
            CreateWeaponPickups();
            CreateMovementControls();
            CreatePathfindingButton();
            CreateEnemyDijkstraButton();
            CreatePlayerHealthDisplay();
            CreateElevatorDialogue();
            CreateObjectiveArrow();
            CreateDiscoveryOverlay();
            CreateCoordinateGrid();
            CreateDialogueBox();
            CreateProgressBar();
            CreatePathfindingConfirmDialog();
            // Show main menu first; menu will start maze preview which animates then starts the loop
            ShowMainMenu();
        }

        private void CreateMovementControls()
        {
            Border panel = new Border
            {
                Background = new SolidColorBrush(Color.FromArgb(220, 20, 20, 28)),
                BorderBrush = Brushes.SteelBlue,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(6),
                Padding = new Thickness(10)
            };

            StackPanel stack = new StackPanel();

            TextBlock speedLabel = new TextBlock
            {
                Text = "Move Speed",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontWeight = FontWeights.Bold
            };
            stack.Children.Add(speedLabel);

            speedSlider = new Slider
            {
                Width = 180,
                Minimum = 0.5,
                Maximum = 8.0,
                Value = 1.0,
                TickFrequency = 0.5,
                IsSnapToTickEnabled = false
            };
            speedSlider.ValueChanged += (s, e) => moveSpeedMultiplier = speedSlider.Value;
            stack.Children.Add(speedSlider);

            noclipCheckBox = new CheckBox
            {
                Content = "Walk Through Walls",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                Margin = new Thickness(0, 8, 0, 0)
            };
            noclipCheckBox.Checked += (s, e) => noclipEnabled = true;
            noclipCheckBox.Unchecked += (s, e) => noclipEnabled = false;
            stack.Children.Add(noclipCheckBox);

            footstepToggleCheckBox = new CheckBox
            {
                Content = "Show Footsteps",
                Foreground = Brushes.Yellow,
                FontFamily = new FontFamily("Consolas"),
                Margin = new Thickness(0, 8, 0, 0),
                IsChecked = true
            };
            footstepToggleCheckBox.Checked += (s, e) => { footstepsVisible = true; };
            footstepToggleCheckBox.Unchecked += (s, e) => { footstepsVisible = false; };
            stack.Children.Add(footstepToggleCheckBox);

            panel.Child = stack;
            OverlayCanvas.Children.Add(panel);
            Canvas.SetLeft(panel, 12);
            Canvas.SetTop(panel, 130);
        }

        private void CreateDiscoveryOverlay()
        {
            discoveredFlashOverlay = new Border
            {
                Background = new SolidColorBrush(Color.FromArgb(0, 255, 0, 0)),
                Visibility = Visibility.Hidden
            };
            discoveredMessage = new TextBlock
            {
                Text = "YOU HAVE BEEN DISCOVERED, RUN!",
                Foreground = Brushes.Red,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 30,
                FontWeight = FontWeights.Bold,
                Visibility = Visibility.Hidden
            };
            OverlayCanvas.Children.Add(discoveredFlashOverlay);
            OverlayCanvas.Children.Add(discoveredMessage);
        }

        private void CreateWeaponPickups()
        {
            foreach (var wp in weaponPickups)
            {
                GameCanvas.Children.Remove(wp.shape);
                GameCanvas.Children.Remove(wp.label);
            }
            weaponPickups.Clear();
            if (generatedRooms.Count == 0) return;

            WeaponType[] types = { WeaponType.Grenade, WeaponType.Minigun, WeaponType.Rifle };
            for (int i = 0; i < 12; i++)
            {
                var room = generatedRooms[rnd.Next(generatedRooms.Count)];
                var t = types[rnd.Next(types.Length)];
                double jitterX = rnd.NextDouble() * MazeCellSize * Math.Max(1, room.W - 1) - (MazeCellSize * room.W / 2.0);
                double jitterY = rnd.NextDouble() * MazeCellSize * Math.Max(1, room.H - 1) - (MazeCellSize * room.H / 2.0);
                double worldX = (room.CenterCanvasX - 400) + jitterX * 0.4;
                double worldY = (room.CenterCanvasY - 225) + jitterY * 0.4;

                Brush c = t == WeaponType.Grenade ? Brushes.OrangeRed :
                  t == WeaponType.Minigun ? Brushes.Gold : Brushes.LightBlue;

                Rectangle shape = new Rectangle
                {
                    Width = 50,
                    Height = 30,
                    Fill = c,
                    Stroke = Brushes.White,
                    StrokeThickness = 3
                };
                TextBlock label = new TextBlock
                {
                    Text = t.ToString().ToUpper(),
                    Foreground = c,
                    FontFamily = new FontFamily("Consolas"),
                    FontSize = 13,
                    FontWeight = FontWeights.Bold
                };

                // make weapons visually pop
                shape.Effect = new DropShadowEffect { Color = ((SolidColorBrush)c).Color, BlurRadius = 15, ShadowDepth = 0, Opacity = 0.9 };
                Canvas.SetZIndex(shape, 500);

                GameCanvas.Children.Add(shape);
                GameCanvas.Children.Add(label);
                weaponPickups.Add(new WeaponPickup { type = t, worldX = worldX, worldY = worldY, shape = shape, label = label });
            }
        }

        private void UpdateWeaponPickups()
        {
            List<WeaponPickup> toRemove = new List<WeaponPickup>();

            foreach (var wp in weaponPickups)
            {
                double sx = 400 + wp.worldX;
                double sy = 225 + wp.worldY;
                Canvas.SetLeft(wp.shape, sx - 25);
                Canvas.SetTop(wp.shape, sy - 15);
                Canvas.SetLeft(wp.label, sx + 10);
                Canvas.SetTop(wp.label, sy - 6);

                // Check for player pickup
                double distToPlayer = Math.Sqrt(Math.Pow(wp.worldX - player.relativeX, 2) + Math.Pow(wp.worldY - player.relativeY, 2));
                if (distToPlayer < 60)
                {
                    // Show pickup message
                    dialogueMessageBox.Visibility = Visibility.Visible;
                    dialogueText.Text = $"Picked up {wp.type}!";

                    GameCanvas.Children.Remove(wp.shape);
                    GameCanvas.Children.Remove(wp.label);
                    toRemove.Add(wp);
                }
            }

            foreach (var wp in toRemove)
                weaponPickups.Remove(wp);
        }

        // Track which room visuals belong to which door for hiding on unlock
        private Dictionary<int, List<Rectangle>> doorIdToRoomVisuals = new Dictionary<int, List<Rectangle>>();

        private void CreateKeysAndLockedDoors()
        {
            foreach (var k in keys) if (k.shape != null) GameCanvas.Children.Remove(k.shape);
            foreach (var d in lockedDoors) if (d.shape != null) GameCanvas.Children.Remove(d.shape);
            keys.Clear();
            lockedDoors.Clear();
            seekerHeldKeyId = -1;
            roomCellCoordinates.Clear();
            doorIdToRoomVisuals.Clear();

            if (generatedRooms.Count < LockedRoomCount + 1) return;

            // Rainbow palette: R,O,Y,G,LB,DB,V
            Brush[] palette = { Brushes.Red, Brushes.Orange, Brushes.Yellow, Brushes.Lime, Brushes.LightBlue, Brushes.DeepSkyBlue, Brushes.Violet };

            // Select 7 rooms in large open areas (farthest from entry)
            var selectedRooms = generatedRooms
        .OrderByDescending(r => mazeDistFromPrimaryEntry[r.CenterCellX, r.CenterCellY])
        .Take(LockedRoomCount)
        .ToList();

            // Store room cell coordinates for pathfinding
            foreach (var room in selectedRooms)
            {
                roomCellCoordinates.Add((room.CenterCellX, room.CenterCellY));
            }

            // Clear previous room visuals
            foreach (var rv in roomVisuals) GameCanvas.Children.Remove(rv);
            roomVisuals.Clear();

            // Create 7 keys: red key spawns near player, subsequent keys spawn in their respective rooms
            for (int i = 0; i < LockedRoomCount; i++)
            {
                // Determine key color (current) and which room it spawns in
                int keyColor = i; // 0=red, 1=orange, ..., 6=violet
                int spawnRoomIndex = (i - 1 + LockedRoomCount) % LockedRoomCount; // Previous room in sequence (red room has orange key)

                Ellipse keyShape = new Ellipse
                {
                    Width = 40,
                    Height = 40,
                    Fill = palette[keyColor],
                    Stroke = Brushes.White,
                    StrokeThickness = 2
                };

                keyShape.Effect = new DropShadowEffect
                {
                    Color = ((SolidColorBrush)palette[keyColor]).Color,
                    BlurRadius = 15,
                    ShadowDepth = 0,
                    Opacity = 0.8
                };

                double keyWorldX, keyWorldY;

                if (i == 0)
                {
                    // Red key spawns near player start position
                    keyWorldX = mazeEntryWorldX + (rnd.NextDouble() - 0.5) * 100;
                    keyWorldY = mazeEntryWorldY + (rnd.NextDouble() - 0.5) * 100;
                }
                else
                {
                    // Other keys spawn in their respective rooms with small jitter
                    var spawnRoom = selectedRooms[spawnRoomIndex];
                    double jitterX = (rnd.NextDouble() - 0.5) * MazeCellSize * 0.8;
                    double jitterY = (rnd.NextDouble() - 0.5) * MazeCellSize * 0.8;
                    keyWorldX = (spawnRoom.CenterCanvasX - 400) + jitterX;
                    keyWorldY = (spawnRoom.CenterCanvasY - 225) + jitterY;
                }

                keys.Add(new KeyItem { id = keyColor, color = palette[keyColor], worldX = keyWorldX, worldY = keyWorldY, shape = keyShape, pickedUp = false });
                GameCanvas.Children.Add(keyShape);
            }

            // Create doors on room perimeters and solid colored border walls
            for (int i = 0; i < selectedRooms.Count; i++)
            {
                var room = selectedRooms[i];
                double roomWidth = room.W * MazeCellSize * 0.75; // Smaller rooms
                double roomHeight = room.H * MazeCellSize * 0.75;
                double roomLeft = room.CenterCanvasX - roomWidth / 2;
                double roomTop = room.CenterCanvasY - roomHeight / 2;
                double right = roomLeft + roomWidth;
                double bottom = roomTop + roomHeight;

                // Create solid colored walls around the room (like maze walls)
                double wallThickness = 20;
                doorIdToRoomVisuals[i] = new List<Rectangle>();

                // Top wall
                Rectangle wallTop = new Rectangle
                {
                    Width = roomWidth,
                    Height = wallThickness,
                    Fill = palette[i],
                    Opacity = 0.9,
                    Stroke = Brushes.White,
                    StrokeThickness = 2
                };
                Canvas.SetLeft(wallTop, roomLeft);
                Canvas.SetTop(wallTop, roomTop - wallThickness);
                GameCanvas.Children.Add(wallTop);
                roomVisuals.Add(wallTop);
                doorIdToRoomVisuals[i].Add(wallTop);

                // Left wall
                Rectangle wallLeft = new Rectangle
                {
                    Width = wallThickness,
                    Height = roomHeight,
                    Fill = palette[i],
                    Opacity = 0.9,
                    Stroke = Brushes.White,
                    StrokeThickness = 2
                };
                Canvas.SetLeft(wallLeft, roomLeft - wallThickness);
                Canvas.SetTop(wallLeft, roomTop);
                GameCanvas.Children.Add(wallLeft);
                roomVisuals.Add(wallLeft);
                doorIdToRoomVisuals[i].Add(wallLeft);

                // Right wall
                Rectangle wallRight = new Rectangle
                {
                    Width = wallThickness,
                    Height = roomHeight,
                    Fill = palette[i],
                    Opacity = 0.9,
                    Stroke = Brushes.White,
                    StrokeThickness = 2
                };
                Canvas.SetLeft(wallRight, right);
                Canvas.SetTop(wallRight, roomTop);
                GameCanvas.Children.Add(wallRight);
                roomVisuals.Add(wallRight);
                doorIdToRoomVisuals[i].Add(wallRight);

                // Bottom wall
                Rectangle wallBottom = new Rectangle
                {
                    Width = roomWidth,
                    Height = wallThickness,
                    Fill = palette[i],
                    Opacity = 0.9,
                    Stroke = Brushes.White,
                    StrokeThickness = 2
                };
                Canvas.SetLeft(wallBottom, roomLeft);
                Canvas.SetTop(wallBottom, bottom);
                GameCanvas.Children.Add(wallBottom);
                roomVisuals.Add(wallBottom);
                doorIdToRoomVisuals[i].Add(wallBottom);

                // Create thick rectangular door on a random accessible side
                // Try multiple times to find an accessible side (not blocked by maze walls)
                bool doorPlaced = false;
                int maxAttempts = 4;
                List<int> sides = new List<int> { 0, 1, 2, 3 };
                sides = sides.OrderBy(x => rnd.Next()).ToList(); // Shuffle sides

                foreach (int side in sides)
                {
                    double doorX = room.CenterCanvasX;
                    double doorY = room.CenterCanvasY;
                    double doorWidth = MazeCellSize * 0.5;
                    double doorHeight = 30;

                    if (side == 0) // Top
                    {
                        doorX = roomLeft + (roomWidth - doorWidth) * 0.5;
                        doorY = roomTop - 15;
                        // Check if there's a clear cell directly above the room (north corridor)
                        int cellX = room.CenterCellX;
                        int cellY = room.Y - 1;
                        if (cellY >= 0 && cellY < MazeRows && cellX >= 0 && cellX < MazeCols && !mazeCells[cellX, cellY].South)
                        {
                            doorPlaced = true;
                        }
                    }
                    else if (side == 1) // Bottom
                    {
                        doorX = roomLeft + (roomWidth - doorWidth) * 0.5;
                        doorY = bottom + 15;
                        // Check if there's a clear cell directly below the room (south corridor)
                        int cellX = room.CenterCellX;
                        int cellY = room.Y + room.H;
                        if (cellY >= 0 && cellY < MazeRows && cellX >= 0 && cellX < MazeCols && !mazeCells[cellX, cellY].North)
                        {
                            doorPlaced = true;
                        }
                    }
                    else if (side == 2) // Left
                    {
                        doorX = roomLeft - 15;
                        doorY = roomTop + (roomHeight - doorHeight) * 0.5;
                        double temp = doorWidth;
                        doorWidth = doorHeight;
                        doorHeight = temp;
                        // Check if there's a clear cell directly left of the room (west corridor)
                        int cellX = room.X - 1;
                        int cellY = room.CenterCellY;
                        if (cellX >= 0 && cellX < MazeCols && cellY >= 0 && cellY < MazeRows && !mazeCells[cellX, cellY].East)
                        {
                            doorPlaced = true;
                        }
                    }
                    else // Right
                    {
                        doorX = right + 15;
                        doorY = roomTop + (roomHeight - doorHeight) * 0.5;
                        double temp = doorWidth;
                        doorWidth = doorHeight;
                        doorHeight = temp;
                        // Check if there's a clear cell directly right of the room (east corridor)
                        int cellX = room.X + room.W;
                        int cellY = room.CenterCellY;
                        if (cellX >= 0 && cellX < MazeCols && cellY >= 0 && cellY < MazeRows && !mazeCells[cellX, cellY].West)
                        {
                            doorPlaced = true;
                        }
                    }

                    if (doorPlaced)
                    {
                        Rectangle doorShape = new Rectangle
                        {
                            Width = doorWidth,
                            Height = doorHeight,
                            Fill = new SolidColorBrush(Color.FromArgb(200, ((SolidColorBrush)palette[i]).Color.R, ((SolidColorBrush)palette[i]).Color.G, ((SolidColorBrush)palette[i]).Color.B)),
                            Stroke = Brushes.White,
                            StrokeThickness = 3
                        };

                        Canvas.SetLeft(doorShape, doorX - doorWidth / 2);
                        Canvas.SetTop(doorShape, doorY - doorHeight / 2);
                        GameCanvas.Children.Add(doorShape);
                        Canvas.SetZIndex(doorShape, 501); // Ensure doors render above walls

                        double doorWorldX = doorX - 400;
                        double doorWorldY = doorY - 225;
                        lockedDoors.Add(new LockedDoor { id = i, color = palette[i], worldX = doorWorldX, worldY = doorWorldY, shape = doorShape, unlocked = false });
                        break;
                    }
                }

                // Fallback if no accessible side found (shouldn't happen in well-formed mazes)
                if (!doorPlaced)
                {
                    double doorX = roomLeft + (roomWidth - MazeCellSize * 0.5) * 0.5;
                    double doorY = roomTop - 15;
                    double doorWidth = MazeCellSize * 0.5;
                    double doorHeight = 30;

                    Rectangle doorShape = new Rectangle
                    {
                        Width = doorWidth,
                        Height = doorHeight,
                        Fill = new SolidColorBrush(Color.FromArgb(200, ((SolidColorBrush)palette[i]).Color.R, ((SolidColorBrush)palette[i]).Color.G, ((SolidColorBrush)palette[i]).Color.B)),
                        Stroke = Brushes.White,
                        StrokeThickness = 3
                    };

                    Canvas.SetLeft(doorShape, doorX - doorWidth / 2);
                    Canvas.SetTop(doorShape, doorY - doorHeight / 2);
                    GameCanvas.Children.Add(doorShape);
                    Canvas.SetZIndex(doorShape, 501);

                    double doorWorldX = doorX - 400;
                    double doorWorldY = doorY - 225;
                    lockedDoors.Add(new LockedDoor { id = i, color = palette[i], worldX = doorWorldX, worldY = doorWorldY, shape = doorShape, unlocked = false });
                }
            }
        }

        private void UpdateKeysAndLockedDoors()
        {
            // Key pickup
            foreach (var key in keys)
            {
                if (key.pickedUp)
                {
                    key.shape.Visibility = Visibility.Hidden;
                    continue;
                }

                double sx = 400 + key.worldX;
                double sy = 225 + key.worldY;
                key.shape.Visibility = Visibility.Visible;
                Canvas.SetLeft(key.shape, sx - key.shape.Width / 2);
                Canvas.SetTop(key.shape, sy - key.shape.Height / 2);

                // Only seeker can pick up keys
                double d = Math.Sqrt(Math.Pow(key.worldX - player.relativeX, 2) + Math.Pow(key.worldY - player.relativeY, 2));
                if (d < 50 && seekerHeldKeyId == -1)
                {
                    key.pickedUp = true;
                    seekerHeldKeyId = key.id;
                }
            }

            // Door interaction
            foreach (var door in lockedDoors)
            {
                double sx = 400 + door.worldX;
                double sy = 225 + door.worldY;

                if (!door.unlocked)
                {
                    door.shape.Visibility = Visibility.Visible;
                    Canvas.SetLeft(door.shape, sx - door.shape.Width / 2);
                    Canvas.SetTop(door.shape, sy - door.shape.Height / 2);

                    double ds = Math.Sqrt(Math.Pow(door.worldX - player.relativeX, 2) + Math.Pow(door.worldY - player.relativeY, 2));

                    // Show unlock prompt when near a locked door and holding matching key
                    if (ds < 90 && seekerHeldKeyId == door.id)
                    {
                        nearbyDoorForUnlock = door;
                        if (unlockPrompt == null)
                        {
                            unlockPrompt = new TextBlock { Foreground = Brushes.White, FontFamily = new FontFamily("Consolas"), FontSize = 14, FontWeight = FontWeights.Bold };
                            OverlayCanvas.Children.Add(unlockPrompt);
                        }
                        unlockPrompt.Text = "Press E to unlock door";
                        Canvas.SetLeft(unlockPrompt, 220);
                        Canvas.SetTop(unlockPrompt, OverlayCanvas.ActualHeight - 120);

                        if (Keyboard.IsKeyDown(Key.E))
                        {
                            door.unlocked = true;
                            seekerHeldKeyId = -1;
                            unlockedKeysCount++;
                            AnimateDoorOpen(door);
                            if (unlockPrompt != null) { OverlayCanvas.Children.Remove(unlockPrompt); unlockPrompt = null; }
                            nearbyDoorForUnlock = null;

                            // Update progress bar (7 doors = 100%, so 7.5% per door)
                            UpdateProgressBar();

                            // Hide room walls when door is unlocked
                            if (doorIdToRoomVisuals.TryGetValue(door.id, out var roomWalls))
                            {
                                foreach (var wall in roomWalls)
                                {
                                    wall.Visibility = Visibility.Hidden;
                                }
                            }

                            // Spawn green exit portal when violet door (last door, id=6) is unlocked
                            if (door.id == LockedRoomCount - 1 && !exitPortalSpawned)
                            {
                                // Spawn portal in the violet room location
                                if (door.id < lockedDoors.Count)
                                {
                                    var violetRoomCenter = new Point(
                                      400 + door.worldX,
                                      225 + door.worldY
                                    );
                                    Portal p = new Portal(door.worldX, door.worldY, Brushes.LimeGreen, 0);
                                    portals.Add(p);
                                    GameCanvas.Children.Add(p.shape);
                                    exitPortalSpawned = true;
                                }
                            }
                        }
                    }
                    else if (nearbyDoorForUnlock == door && (ds >= 90 || seekerHeldKeyId != door.id))
                    {
                        nearbyDoorForUnlock = null;
                        if (unlockPrompt != null) { OverlayCanvas.Children.Remove(unlockPrompt); unlockPrompt = null; }
                    }
                }
                else
                {
                    door.shape.Visibility = Visibility.Hidden;
                }
            }

            if (keyStatusText != null)
                keyStatusText.Text = seekerHeldKeyId >= 0 ? $"Key: {seekerHeldKeyId + 1}" : "Key: none";
        }

        private void ShowMazeGenerationPreview()
        {
            mazePreviewOverlay = new Border
            {
                Background = new SolidColorBrush(Color.FromArgb(235, 8, 8, 12)),
                BorderBrush = Brushes.Cyan,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(8)
            };
            mazePreviewCanvas = new Canvas { Width = 800, Height = 800 };
            TextBlock title = new TextBlock
            {
                Text = "GENERATING MAZE...",
                Foreground = Brushes.Cyan,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 18,
                FontWeight = FontWeights.Bold
            };
            Canvas.SetLeft(title, 20);
            Canvas.SetTop(title, 10);
            mazePreviewCanvas.Children.Add(title);
            mazePreviewOverlay.Child = mazePreviewCanvas;
            OverlayCanvas.Children.Add(mazePreviewOverlay);
            Canvas.SetLeft(mazePreviewOverlay, (OverlayCanvas.ActualWidth - 800) / 2);
            Canvas.SetTop(mazePreviewOverlay, (OverlayCanvas.ActualHeight - 800) / 2);

            // Prepare a visible step-by-step preview using the same obstacles but reveal in batches
            double previewScale = 760.0 / (MazeCols * MazeCellSize);
            foreach (var obs in obstacles)
            {
                Line ln = new Line
                {
                    X1 = 20 + (Canvas.GetLeft(obs) * previewScale + 380),
                    Y1 = 30 + (Canvas.GetTop(obs) * previewScale + 380),
                    X2 = 20 + ((Canvas.GetLeft(obs) + obs.Width) * previewScale + 380),
                    Y2 = 30 + ((Canvas.GetTop(obs) + obs.Height) * previewScale + 380),
                    Stroke = Brushes.DimGray,
                    StrokeThickness = 1,
                    Opacity = 0
                };
                mazePreviewCanvas.Children.Add(ln);
                mazePreviewLines.Add(ln);
            }

            mazePreviewStep = 0;
            mazePreviewTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(18) };
            mazePreviewTimer.Tick += (s, e) =>
            {
                int batch = 6; // reveal fewer lines per tick to make preview more observable
                for (int i = 0; i < batch && mazePreviewStep < mazePreviewLines.Count; i++, mazePreviewStep++)
                    mazePreviewLines[mazePreviewStep].Opacity = 0.95;

                if (mazePreviewStep >= mazePreviewLines.Count)
                {
                    mazePreviewTimer.Stop();
                    OverlayCanvas.Children.Remove(mazePreviewOverlay);
                    StartLoop();
                }
            };
            mazePreviewTimer.Start();
        }

        private void CreateWorldBorder()
        {
            worldBorder = new Rectangle
            {
                Width = WorldSize * 2,
                Height = WorldSize * 2,
                Stroke = Brushes.DarkRed,
                StrokeThickness = 3,
                Fill = Brushes.Transparent
            };
            Canvas.SetLeft(worldBorder, -WorldSize);
            Canvas.SetTop(worldBorder, -WorldSize);
            GameCanvas.Children.Add(worldBorder);
        }

        private void CreatePlayers()
        {
            player = new Player(Brushes.Cyan, Brushes.LightCyan, 0, 0, "Player");
            GameCanvas.Children.Add(player.aimCircle);
            GameCanvas.Children.Add(player.aimTriangle);
            GameCanvas.Children.Add(player.rect);
            GameCanvas.Children.Add(player.healthBackground);
            GameCanvas.Children.Add(player.healthBar);
        }

        private void CreateObjectiveArrow()
        {
            objectiveArrow = new Polygon
            {
                Fill = Brushes.LimeGreen,
                Stroke = Brushes.Black,
                StrokeThickness = 1.5,
                Points = new PointCollection
    {
     new Point(0, -12),
     new Point(8, 10),
     new Point(0, 6),
     new Point(-8, 10)
    },
                Visibility = Visibility.Visible
            };

            OverlayCanvas.Children.Add(objectiveArrow);
            Canvas.SetLeft(objectiveArrow, 60);
            Canvas.SetTop(objectiveArrow, 70);
        }

        private void UpdateObjectiveArrow()
        {
            if (objectiveArrow == null) return;

            // Aim arrow to current objective (keys/doors will set this later).
            // For now: point towards the maze exit.
            double targetWorldX = mazeExitWorldX;
            double targetWorldY = mazeExitWorldY;

            double dx = targetWorldX - 0;
            double dy = targetWorldY - 0;
            double angle = Math.Atan2(dy, dx) * 180 / Math.PI + 90;
            objectiveArrow.RenderTransform = new RotateTransform(angle);

            // Position arrow near the minimap area.
            Canvas.SetLeft(objectiveArrow, OverlayCanvas.ActualWidth - MinimapSize - 22);
            Canvas.SetTop(objectiveArrow, 10 + MinimapSize + 28);
        }

        private void CreatePathfindingButton()
        {
            pathfindingButton = new Button
            {
                Content = "Pathfinding Cheats",
                Width = 170,
                Height = 38,
                Background = new SolidColorBrush(Color.FromRgb(30, 30, 40)),
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                BorderBrush = Brushes.Red,
                BorderThickness = new Thickness(2)
            };

            pathfindingButton.Click += (s, e) =>
            {
                // Toggle a small panel with room targets
                if (pathfindingPanel == null) CreatePathfindingPanel();
                pathfindingPanel.Visibility = pathfindingPanel.Visibility == Visibility.Visible ? Visibility.Hidden : Visibility.Visible;
                pathfindingCheatEnabled = pathfindingPanel.Visibility == Visibility.Visible;
                pathfindingButton.BorderBrush = pathfindingCheatEnabled ? Brushes.LimeGreen : Brushes.Red;
                if (!pathfindingCheatEnabled) ClearPathfindingVisuals();
            };

            OverlayCanvas.Children.Add(pathfindingButton);
            // Move button away from control toggle/minimap cluster.
            Canvas.SetLeft(pathfindingButton, 16);
            Canvas.SetBottom(pathfindingButton, 20);
        }

        private void CreatePathfindingPanel()
        {
            pathfindingPanel = new Border
            {
                Width = 220,
                Height = 260,
                Background = new SolidColorBrush(Color.FromArgb(230, 12, 12, 18)),
                BorderBrush = Brushes.Cyan,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(6)
            };

            StackPanel sp = new StackPanel { Margin = new Thickness(8) };
            TextBlock t = new TextBlock { Text = "Pathfind to room:", Foreground = Brushes.White, FontFamily = new FontFamily("Consolas"), FontWeight = FontWeights.Bold };
            sp.Children.Add(t);

            string[] names = { "RED", "ORANGE", "YELLOW", "GREEN", "L.BLUE", "D.BLUE", "VIOLET" };
            Brush[] brushes = { Brushes.Red, Brushes.Orange, Brushes.Yellow, Brushes.Lime, Brushes.LightBlue, Brushes.DeepSkyBlue, Brushes.Violet };

            for (int i = 0; i < 7; i++)
            {
                int idx = i;
                Button b = new Button { Content = names[i], Background = brushes[i], Foreground = Brushes.Black, Margin = new Thickness(0, 6, 0, 0), Height = 28 };
                b.Click += (s, e) =>
                {
                    // Pathfind to room center cell (now stored in roomCellCoordinates)
                    if (idx >= 0 && idx < roomCellCoordinates.Count)
                    {
                        var cell = roomCellCoordinates[idx];
                        var start = WorldToCell(player.relativeX, player.relativeY);
                        var path = ComputeAStarShortestPath(start, cell);
                        if (path != null && path.Count > 1)
                        {
                            ClearPathfindingVisuals();
                            // draw path as permanent visuals
                            for (int pi = 0; pi < path.Count - 1; pi++)
                                DrawPathEdge(path[pi], path[pi + 1], Brushes.LimeGreen, 0.95, keepPermanent: true, thickness: 6);
                            pathfindingPanel.Visibility = Visibility.Hidden;
                            pathfindingCheatEnabled = true;
                            pathfindingButton.BorderBrush = Brushes.LimeGreen;
                        }
                    }
                };
                sp.Children.Add(b);
            }

            pathfindingPanel.Child = sp;
            OverlayCanvas.Children.Add(pathfindingPanel);
            Canvas.SetRight(pathfindingPanel, 200);
            Canvas.SetBottom(pathfindingPanel, 20 + 40);
            pathfindingPanel.Visibility = Visibility.Hidden;
        }

        private void CreateEnemyDijkstraButton()
        {
            enemyDijkstraButton = new Button
            {
                Content = "Enemy Dijkstra",
                Width = 170,
                Height = 36,
                Background = new SolidColorBrush(Color.FromRgb(30, 30, 40)),
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                BorderBrush = Brushes.OrangeRed,
                BorderThickness = new Thickness(2)
            };

            enemyDijkstraButton.Click += (s, e) =>
            {
                enemyDijkstraEnabled = !enemyDijkstraEnabled;
                enemyDijkstraButton.BorderBrush = enemyDijkstraEnabled ? Brushes.LimeGreen : Brushes.OrangeRed;
                if (!enemyDijkstraEnabled) ClearEnemyDistanceOverlays();
                else
                {
                    enemyDijkstraElapsed = 0;
                    RunEnemyDijkstraScan();
                }
            };

            OverlayCanvas.Children.Add(enemyDijkstraButton);
            Canvas.SetLeft(enemyDijkstraButton, 16);
            Canvas.SetBottom(enemyDijkstraButton, 64);
        }

        private void ClearPathfindingVisuals()
        {
            foreach (var v in pathfindingVisuals)
                GameCanvas.Children.Remove(v);
            pathfindingVisuals.Clear();

            foreach (var v in permanentPathVisuals)
                GameCanvas.Children.Remove(v);
            permanentPathVisuals.Clear();

            edgeVisuals.Clear();
            fadeQueue.Clear();
        }

        private void ShiftPathfindingVisuals(double dx, double dy)
        {
            foreach (var s in pathfindingVisuals)
            {
                if (s is Line ln)
                {
                    ln.X1 += dx; ln.X2 += dx;
                    ln.Y1 += dy; ln.Y2 += dy;
                }
                else if (s is Polygon pg)
                {
                    PointCollection updated = new PointCollection();
                    foreach (var p in pg.Points)
                        updated.Add(new Point(p.X + dx, p.Y + dy));
                    pg.Points = updated;
                }
            }
        }

        private void ShiftEnemyRouteVisuals(double dx, double dy)
        {
            foreach (var s in nearestEnemyRouteVisuals)
            {
                if (s is Line ln)
                {
                    ln.X1 += dx; ln.X2 += dx;
                    ln.Y1 += dy; ln.Y2 += dy;
                }
            }
        }

        private void ClearEnemyDistanceOverlays()
        {
            foreach (var kv in enemyDistanceLabels)
                OverlayCanvas.Children.Remove(kv.Value);
            enemyDistanceLabels.Clear();
            enemyRouteDistance.Clear();
            nearestEnemies.Clear();
            foreach (var s in nearestEnemyRouteVisuals)
                GameCanvas.Children.Remove(s);
            nearestEnemyRouteVisuals.Clear();
            nearestEnemyRouteCells.Clear();
        }

        private IEnumerable<(int nx, int ny)> WalkableNeighbors(int x, int y)
        {
            var c = mazeCells[x, y];
            if (!c.North && y > 0) yield return (x, y - 1);
            if (!c.South && y < MazeRows - 1) yield return (x, y + 1);
            if (!c.West && x > 0) yield return (x - 1, y);
            if (!c.East && x < MazeCols - 1) yield return (x + 1, y);
        }

        private int[,] ComputeDijkstra((int x, int y) start)
        {
            int[,] dist = new int[MazeCols, MazeRows];
            for (int x = 0; x < MazeCols; x++)
                for (int y = 0; y < MazeRows; y++)
                    dist[x, y] = int.MaxValue;

            var unsettled = new List<(int x, int y)>();
            dist[start.x, start.y] = 0;
            unsettled.Add(start);

            while (unsettled.Count > 0)
            {
                int bestIdx = 0;
                int bestDist = dist[unsettled[0].x, unsettled[0].y];
                for (int i = 1; i < unsettled.Count; i++)
                {
                    int d = dist[unsettled[i].x, unsettled[i].y];
                    if (d < bestDist)
                    {
                        bestDist = d;
                        bestIdx = i;
                    }
                }

                var cur = unsettled[bestIdx];
                unsettled.RemoveAt(bestIdx);

                foreach (var n in WalkableNeighbors(cur.x, cur.y))
                {
                    int alt = bestDist + 1;
                    if (alt < dist[n.nx, n.ny])
                    {
                        dist[n.nx, n.ny] = alt;
                        unsettled.Add((n.nx, n.ny));
                    }
                }
            }

            return dist;
        }

        private List<(int x, int y)> BuildShortestPathCells((int x, int y) start, (int x, int y) goal)
        {
            // Keep BFS implementation for compatibility; A* will be used via ComputeAStarShortestPath
            Queue<(int x, int y)> q = new Queue<(int x, int y)>();
            Dictionary<int, int> parent = new Dictionary<int, int>();
            HashSet<int> seen = new HashSet<int>();
            int sIdx = CellIndex(start.x, start.y);
            int gIdx = CellIndex(goal.x, goal.y);
            q.Enqueue(start);
            seen.Add(sIdx);

            while (q.Count > 0)
            {
                var cur = q.Dequeue();
                int cIdx = CellIndex(cur.x, cur.y);
                if (cIdx == gIdx) break;
                foreach (var n in WalkableNeighbors(cur.x, cur.y))
                {
                    int nIdx = CellIndex(n.nx, n.ny);
                    if (seen.Contains(nIdx)) continue;
                    seen.Add(nIdx);
                    parent[nIdx] = cIdx;
                    q.Enqueue((n.nx, n.ny));
                }
            }

            if (!seen.Contains(gIdx)) return new List<(int x, int y)>();
            List<(int x, int y)> path = new List<(int x, int y)>();
            int curIdx = gIdx;
            while (true)
            {
                path.Add((curIdx / MazeRows, curIdx % MazeRows));
                if (curIdx == sIdx) break;
                curIdx = parent[curIdx];
            }
            path.Reverse();
            return path;
        }

        // A* implementation returning cell list from start to goal (inclusive)
        private List<(int x, int y)> ComputeAStarShortestPath((int x, int y) start, (int x, int y) goal)
        {
            var open = new SortedSet<(double f, int id, int x, int y)>();
            var gscore = new Dictionary<int, double>();
            var cameFrom = new Dictionary<int, int>();

            int startIdx = CellIndex(start.x, start.y);
            int goalIdx = CellIndex(goal.x, goal.y);

            gscore[startIdx] = 0;
            double h0 = Math.Abs(start.x - goal.x) + Math.Abs(start.y - goal.y);
            open.Add((h0, startIdx, start.x, start.y));

            HashSet<int> closed = new HashSet<int>();

            while (open.Count > 0)
            {
                var cur = open.Min;
                open.Remove(cur);
                int cx = cur.x;
                int cy = cur.y;
                int cIdx = CellIndex(cx, cy);
                if (cIdx == goalIdx) break;
                if (closed.Contains(cIdx)) continue;
                closed.Add(cIdx);

                foreach (var n in WalkableNeighbors(cx, cy))
                {
                    int nIdx = CellIndex(n.nx, n.ny);
                    if (closed.Contains(nIdx)) continue;
                    double tentativeG = gscore[cIdx] + 1;
                    if (!gscore.TryGetValue(nIdx, out double existingG) || tentativeG < existingG)
                    {
                        cameFrom[nIdx] = cIdx;
                        gscore[nIdx] = tentativeG;
                        double f = tentativeG + Math.Abs(n.nx - goal.x) + Math.Abs(n.ny - goal.y);
                        open.Add((f, nIdx, n.nx, n.ny));
                    }
                }
            }

            if (!cameFrom.ContainsKey(goalIdx) && startIdx != goalIdx) return new List<(int x, int y)>();
            List<(int x, int y)> path = new List<(int x, int y)>();
            int curIdx = goalIdx;
            path.Add((curIdx / MazeRows, curIdx % MazeRows));
            while (curIdx != startIdx)
            {
                if (!cameFrom.TryGetValue(curIdx, out int parent)) break;
                curIdx = parent;
                path.Add((curIdx / MazeRows, curIdx % MazeRows));
            }
            path.Reverse();
            return path;
        }

        private void DrawNearestEnemyRoute()
        {
            foreach (var s in nearestEnemyRouteVisuals)
                GameCanvas.Children.Remove(s);
            nearestEnemyRouteVisuals.Clear();
            nearestEnemyRouteCells.Clear();

            if (nearestEnemies.Count == 0) return;
            Enemy nearest = nearestEnemies.OrderBy(e => enemyRouteDistance.TryGetValue(e, out int d) ? d : int.MaxValue).FirstOrDefault();
            if (nearest == null) return;

            var start = WorldToCell(nearest.relativeX, nearest.relativeY);
            var goal = WorldToCell(player.relativeX, player.relativeY);
            var path = BuildShortestPathCells(start, goal);
            if (path.Count < 2) return;
            nearestEnemyRouteCells.AddRange(path);

            for (int i = 0; i < path.Count - 1; i++)
            {
                Point a = CellCenterCanvas(path[i].x, path[i].y);
                Point b = CellCenterCanvas(path[i + 1].x, path[i + 1].y);
                Line ln = new Line
                {
                    X1 = a.X,
                    Y1 = a.Y,
                    X2 = b.X,
                    Y2 = b.Y,
                    Stroke = Brushes.Red,
                    StrokeThickness = 4,
                    Opacity = 0.9
                };
                GameCanvas.Children.Add(ln);
                nearestEnemyRouteVisuals.Add(ln);
            }
        }

        private void RunEnemyDijkstraScan()
        {
            if (!enemyDijkstraEnabled || mazeCells == null) return;

            var startCell = WorldToCell(player.relativeX, player.relativeY);
            int[,] distMap = ComputeDijkstra(startCell);

            enemyRouteDistance.Clear();
            nearestEnemies.Clear();

            foreach (var enemy in enemies.Where(e => e.health > 0 && !e.isDead))
            {
                var ec = WorldToCell(enemy.relativeX, enemy.relativeY);
                int d = distMap[ec.x, ec.y];
                if (d != int.MaxValue)
                    enemyRouteDistance[enemy] = d;
            }

            foreach (var e in enemyRouteDistance.OrderBy(kv => kv.Value).Take(3))
                nearestEnemies.Add(e.Key);

            DrawNearestEnemyRoute();
        }

        private void UpdateEnemyDistanceOverlays()
        {
            if (!enemyDijkstraEnabled)
            {
                ClearEnemyDistanceOverlays();
                return;
            }

            foreach (var enemy in enemies.Where(e => e.health > 0 && !e.isDead))
            {
                if (!enemyRouteDistance.TryGetValue(enemy, out int d)) continue;

                if (!enemyDistanceLabels.TryGetValue(enemy, out TextBlock label))
                {
                    label = new TextBlock
                    {
                        FontFamily = new FontFamily("Consolas"),
                        FontSize = 11,
                        FontWeight = FontWeights.Bold
                    };
                    enemyDistanceLabels[enemy] = label;
                    OverlayCanvas.Children.Add(label);
                }

                label.Text = $"d:{d}";
                label.Foreground = nearestEnemies.Contains(enemy) ? Brushes.LimeGreen : Brushes.Orange;
                Canvas.SetLeft(label, 400 + enemy.relativeX + 22);
                Canvas.SetTop(label, 225 + enemy.relativeY - 28);
            }

            // cleanup removed enemies
            foreach (var stale in enemyDistanceLabels.Keys.Where(k => !enemies.Contains(k) || k.health <= 0 || k.isDead).ToList())
            {
                OverlayCanvas.Children.Remove(enemyDistanceLabels[stale]);
                enemyDistanceLabels.Remove(stale);
                enemyRouteDistance.Remove(stale);
                nearestEnemies.Remove(stale);
            }
        }

        private int CellIndex(int x, int y) => x * MazeRows + y;

        private (int x, int y) WorldToCell(double worldX, double worldY)
        {
            double canvasX = 400 + worldX;
            double canvasY = 225 + worldY;
            int cx = (int)Math.Floor((canvasX - mazeOriginCanvasX) / MazeCellSize);
            int cy = (int)Math.Floor((canvasY - mazeOriginCanvasY) / MazeCellSize);
            cx = Math.Max(0, Math.Min(MazeCols - 1, cx));
            cy = Math.Max(0, Math.Min(MazeRows - 1, cy));
            return (cx, cy);
        }

        private Point CellCenterCanvas(int cx, int cy)
        {
            return new Point(
             mazeOriginCanvasX + (cx + 0.5) * MazeCellSize,
             mazeOriginCanvasY + (cy + 0.5) * MazeCellSize
            );
        }

        private void StartPathfindingCheat()
        {
            if (mazeCells == null) return;
            ClearPathfindingVisuals();

            pfStart = WorldToCell(player.relativeX, player.relativeY);
            pfLastStartCell = pfStart;
            pfGoal = (mazeExitCellX, mazeExitCellY); // will switch to next locked door later

            pfVisited = new HashSet<int>();
            pfStack = new Stack<(int x, int y)>();
            pfStack.Push(pfStart);
            pfVisited.Add(CellIndex(pfStart.x, pfStart.y));
            pfRunning = true;
            pfPathFound = false;

            if (pathfindingTimer == null)
            {
                pathfindingTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(28) };
                pathfindingTimer.Tick += (s, e) => PathfindingTick();
            }
            pathfindingTimer.Start();
        }

        private void StartPathfindingCheat((int x, int y) goal)
        {
            if (mazeCells == null) return;
            ClearPathfindingVisuals();

            pfStart = WorldToCell(player.relativeX, player.relativeY);
            pfLastStartCell = pfStart;
            pfGoal = goal;

            pfVisited = new HashSet<int>();
            pfStack = new Stack<(int x, int y)>();
            pfStack.Push(pfStart);
            pfVisited.Add(CellIndex(pfStart.x, pfStart.y));
            pfRunning = true;
            pfPathFound = false;

            if (pathfindingTimer == null)
            {
                pathfindingTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(28) };
                pathfindingTimer.Tick += (s, e) => PathfindingTick();
            }
            pathfindingTimer.Start();
        }

        private void PathfindingTick()
        {
            int fadesPerTick = 8;
            while (fadeQueue.Count > 0 && fadesPerTick-- > 0)
            {
                var item = fadeQueue.Dequeue();
                item.fade -= 0.12;
                if (item.fade <= 0.02)
                {
                    GameCanvas.Children.Remove(item.shape);
                    pathfindingVisuals.Remove(item.shape);
                }
                else
                {
                    item.shape.Opacity = item.fade;
                    fadeQueue.Enqueue(item);
                }
            }

            if (!pfRunning || pfStack == null || pfStack.Count == 0)
            {
                pathfindingTimer?.Stop();
                pfRunning = false;
                return;
            }

            int steps = 1;
            for (int s = 0; s < steps && pfStack.Count > 0; s++)
            {
                var cur = pfStack.Peek();
                if (cur.x == pfGoal.x && cur.y == pfGoal.y)
                {
                    pfRunning = false;
                    pfPathFound = true;
                    pathfindingTimer?.Stop();
                    DrawPathfindingResult();
                    return;
                }

                var cell = mazeCells[cur.x, cur.y];
                var next = new List<(int nx, int ny, bool blocked)>
    {
     (cur.x, cur.y - 1, cell.North),
     (cur.x + 1, cur.y, cell.East),
     (cur.x, cur.y + 1, cell.South),
     (cur.x - 1, cur.y, cell.West)
    }
                .Where(n => !n.blocked && n.nx >= 0 && n.ny >= 0 && n.nx < MazeCols && n.ny < MazeRows)
                .Where(n => !pfVisited.Contains(CellIndex(n.nx, n.ny)))
                .OrderBy(n => Math.Abs(n.nx - pfGoal.x) + Math.Abs(n.ny - pfGoal.y))
                .FirstOrDefault();

                if (next.nx != 0 || next.ny != 0 || (cur.x == 0 && cur.y == 0 && !next.blocked))
                {
                    pfVisited.Add(CellIndex(next.nx, next.ny));
                    DrawPathEdge(cur, (next.nx, next.ny), Brushes.OrangeRed, 0.85, keepPermanent: false);
                    pfStack.Push((next.nx, next.ny));
                }
                else
                {
                    var dead = pfStack.Pop();
                    if (pfStack.Count > 0)
                        FadeEdge(dead, pfStack.Peek());
                }
            }
        }

        private void DrawPathfindingResult()
        {
            if (!pfPathFound || pfStack == null || pfStack.Count < 2) return;
            var path = pfStack.Reverse().ToList();
            for (int i = 0; i < path.Count - 1; i++)
                DrawPathEdge(path[i], path[i + 1], Brushes.LimeGreen, 0.95, keepPermanent: true, thickness: 6);
        }

        private string EdgeKey((int x, int y) a, (int x, int y) b)
        {
            int ai = CellIndex(a.x, a.y);
            int bi = CellIndex(b.x, b.y);
            return ai <= bi ? ai + ":" + bi : bi + ":" + ai;
        }

        private void DrawPathEdge((int x, int y) aCell, (int x, int y) bCell, Brush color, double opacity, bool keepPermanent, double thickness = 3)
        {
            Point a = CellCenterCanvas(aCell.x, aCell.y);
            Point b = CellCenterCanvas(bCell.x, bCell.y);
            var line = new Line
            {
                X1 = a.X,
                Y1 = a.Y,
                X2 = b.X,
                Y2 = b.Y,
                StrokeThickness = thickness,
                Stroke = color,
                Opacity = opacity
            };
            GameCanvas.Children.Add(line);
            pathfindingVisuals.Add(line);
            if (keepPermanent) permanentPathVisuals.Add(line);

            System.Windows.Vector v = b - a;
            if (v.Length > 1)
            {
                v.Normalize();
                System.Windows.Vector p = new System.Windows.Vector(-v.Y, v.X);
                double headLen = keepPermanent ? 20 : 14;
                double headWid = keepPermanent ? 8 : 6;
                Polygon arrow = new Polygon
                {
                    Fill = color,
                    Opacity = opacity,
                    Points = new PointCollection
     {
      b,
      b - v * headLen + p * headWid,
      b - v * headLen - p * headWid
     }
                };
                GameCanvas.Children.Add(arrow);
                pathfindingVisuals.Add(arrow);
                if (keepPermanent) permanentPathVisuals.Add(arrow);

                string key = EdgeKey(aCell, bCell);
                if (!edgeVisuals.ContainsKey(key)) edgeVisuals[key] = new List<Shape>();
                edgeVisuals[key].Add(line);
                edgeVisuals[key].Add(arrow);
            }
        }

        private void FadeEdge((int x, int y) aCell, (int x, int y) bCell)
        {
            string key = EdgeKey(aCell, bCell);
            if (!edgeVisuals.TryGetValue(key, out var shapes)) return;
            foreach (var s in shapes)
                fadeQueue.Enqueue((s, s.Opacity));
            edgeVisuals.Remove(key);
        }

        private void CreateDungeonLayout()
        {
            // Remove previous obstacles (if any)
            foreach (var oldObs in obstacles)
                GameCanvas.Children.Remove(oldObs);
            obstacles.Clear();
            generatedRooms.Clear();
            spawnerRooms.Clear();

            // ------------------------------
            // 1) Perfect maze (DFS carve)
            // ------------------------------
            mazeCells = new MazeCell[MazeCols, MazeRows];
            for (int x = 0; x < MazeCols; x++)
                for (int y = 0; y < MazeRows; y++)
                    mazeCells[x, y] = new MazeCell();

            bool[,] visited = new bool[MazeCols, MazeRows];
            int startX = rnd.Next(MazeCols);
            int startY = rnd.Next(MazeRows);

            Stack<int> stack = new Stack<int>();
            visited[startX, startY] = true;
            stack.Push(startX * MazeRows + startY);

            while (stack.Count > 0)
            {
                int idx = stack.Peek();
                int cx = idx / MazeRows;
                int cy = idx % MazeRows;

                // Build available unvisited neighbors
                List<int> neighbors = new List<int>(4);
                if (cy > 0 && !visited[cx, cy - 1]) neighbors.Add(cx * MazeRows + (cy - 1));
                if (cy < MazeRows - 1 && !visited[cx, cy + 1]) neighbors.Add(cx * MazeRows + (cy + 1));
                if (cx > 0 && !visited[cx - 1, cy]) neighbors.Add((cx - 1) * MazeRows + cy);
                if (cx < MazeCols - 1 && !visited[cx + 1, cy]) neighbors.Add((cx + 1) * MazeRows + cy);

                if (neighbors.Count == 0)
                {
                    stack.Pop();
                    continue;
                }

                int nextIdx = neighbors[rnd.Next(neighbors.Count)];
                int nx = nextIdx / MazeRows;
                int ny = nextIdx % MazeRows;

                // Remove the wall between (cx,cy) and (nx,ny)
                if (nx == cx && ny == cy - 1)
                {
                    mazeCells[cx, cy].North = false;
                    mazeCells[nx, ny].South = false;
                }
                else if (nx == cx && ny == cy + 1)
                {
                    mazeCells[cx, cy].South = false;
                    mazeCells[nx, ny].North = false;
                }
                else if (nx == cx - 1 && ny == cy)
                {
                    mazeCells[cx, cy].West = false;
                    mazeCells[nx, ny].East = false;
                }
                else if (nx == cx + 1 && ny == cy)
                {
                    mazeCells[cx, cy].East = false;
                    mazeCells[nx, ny].West = false;
                }

                visited[nx, ny] = true;
                stack.Push(nextIdx);
            }

            // ------------------------------
            // 2) Add "rooms" by removing walls
            // ------------------------------
            // Rooms are applied after the maze carve so they remain connected.
            int attempts = 0;
            while (generatedRooms.Count < MazeRoomCount && attempts < MazeRoomCount * 200)
            {
                attempts++;

                int w = rnd.Next(MazeRoomMinSize, MazeRoomMaxSize + 1);
                int h = rnd.Next(MazeRoomMinSize, MazeRoomMaxSize + 1);

                // Keep a 1-cell border so we don't accidentally open/remove outer boundary walls too often
                int x0 = rnd.Next(1, MazeCols - w - 1);
                int y0 = rnd.Next(1, MazeRows - h - 1);

                // Reject heavy overlap
                bool overlaps = false;
                foreach (var r in generatedRooms)
                {
                    // Simple rectangle intersection
                    int rx1 = r.X, ry1 = r.Y, rx2 = r.X + r.W, ry2 = r.Y + r.H;
                    int cx1 = x0, cy1 = y0, cx2 = x0 + w, cy2 = y0 + h;
                    bool intersects = cx1 < rx2 && cx2 > rx1 && cy1 < ry2 && cy2 > ry1;
                    if (intersects)
                    {
                        overlaps = true;
                        break;
                    }
                }
                if (overlaps) continue;

                MazeRoom room = new MazeRoom { X = x0, Y = y0, W = w, H = h };

                // Clear internal walls between room cells
                for (int rx = x0; rx < x0 + w; rx++)
                {
                    for (int ry = y0; ry < y0 + h; ry++)
                    {
                        // East neighbor inside room
                        if (rx < x0 + w - 1)
                        {
                            mazeCells[rx, ry].East = false;
                            mazeCells[rx + 1, ry].West = false;
                        }
                        // South neighbor inside room
                        if (ry < y0 + h - 1)
                        {
                            mazeCells[rx, ry].South = false;
                            mazeCells[rx, ry + 1].North = false;
                        }
                    }
                }

                // Punch a few doors into the room perimeter so the room connects to corridors.
                int doorCount = rnd.Next(MazeDoorMin, MazeDoorMax + 1);
                for (int i = 0; i < doorCount; i++)
                {
                    int side = rnd.Next(4); // 0=N,1=S,2=W,3=E
                    if (side == 0)
                    {
                        int doorX = rnd.Next(x0, x0 + w);
                        int cellY = y0;
                        if (cellY > 0)
                        {
                            mazeCells[doorX, cellY].North = false;
                            mazeCells[doorX, cellY - 1].South = false;
                        }
                    }
                    else if (side == 1)
                    {
                        int doorX = rnd.Next(x0, x0 + w);
                        int cellY = y0 + h - 1;
                        if (cellY < MazeRows - 1)
                        {
                            mazeCells[doorX, cellY].South = false;
                            mazeCells[doorX, cellY + 1].North = false;
                        }
                    }
                    else if (side == 2)
                    {
                        int doorY = rnd.Next(y0, y0 + h);
                        int cellX = x0;
                        if (cellX > 0)
                        {
                            mazeCells[cellX, doorY].West = false;
                            mazeCells[cellX - 1, doorY].East = false;
                        }
                    }
                    else
                    {
                        int doorY = rnd.Next(y0, y0 + h);
                        int cellX = x0 + w - 1;
                        if (cellX < MazeCols - 1)
                        {
                            mazeCells[cellX, doorY].East = false;
                            mazeCells[cellX + 1, doorY].West = false;
                        }
                    }
                }

                generatedRooms.Add(room);
            }

            // ------------------------------
            // 3) Choose entry and exit cells
            // ------------------------------
            // Multiple entry points (corners). Use one as the primary spawn.
            mazeEntryCells = new[]
   {
    (0, 0),
    (MazeCols - 1, 0),
    (0, MazeRows - 1),
    (MazeCols - 1, MazeRows - 1)
   };

            var primary = mazeEntryCells[rnd.Next(mazeEntryCells.Length)];
            mazeEntryCellX = primary.x;
            mazeEntryCellY = primary.y;

            // BFS from entry to find the farthest exit
            mazeDistFromPrimaryEntry = new int[MazeCols, MazeRows];
            for (int x = 0; x < MazeCols; x++)
                for (int y = 0; y < MazeRows; y++)
                    mazeDistFromPrimaryEntry[x, y] = -1;

            Queue<int> q = new Queue<int>();
            mazeDistFromPrimaryEntry[mazeEntryCellX, mazeEntryCellY] = 0;
            q.Enqueue(mazeEntryCellX * MazeRows + mazeEntryCellY);

            while (q.Count > 0)
            {
                int idx = q.Dequeue();
                int cx = idx / MazeRows;
                int cy = idx % MazeRows;
                int cd = mazeDistFromPrimaryEntry[cx, cy];

                // North
                if (!mazeCells[cx, cy].North && cy > 0 && mazeDistFromPrimaryEntry[cx, cy - 1] == -1)
                {
                    mazeDistFromPrimaryEntry[cx, cy - 1] = cd + 1;
                    q.Enqueue(cx * MazeRows + (cy - 1));
                }
                // South
                if (!mazeCells[cx, cy].South && cy < MazeRows - 1 && mazeDistFromPrimaryEntry[cx, cy + 1] == -1)
                {
                    mazeDistFromPrimaryEntry[cx, cy + 1] = cd + 1;
                    q.Enqueue(cx * MazeRows + (cy + 1));
                }
                // West
                if (!mazeCells[cx, cy].West && cx > 0 && mazeDistFromPrimaryEntry[cx - 1, cy] == -1)
                {
                    mazeDistFromPrimaryEntry[cx - 1, cy] = cd + 1;
                    q.Enqueue((cx - 1) * MazeRows + cy);
                }
                // East
                if (!mazeCells[cx, cy].East && cx < MazeCols - 1 && mazeDistFromPrimaryEntry[cx + 1, cy] == -1)
                {
                    mazeDistFromPrimaryEntry[cx + 1, cy] = cd + 1;
                    q.Enqueue((cx + 1) * MazeRows + cy);
                }
            }

            int bestDist = -1;
            mazeExitCellX = mazeEntryCellX;
            mazeExitCellY = mazeEntryCellY;

            for (int x = 0; x < MazeCols; x++)
                for (int y = 0; y < MazeRows; y++)
                {
                    int d = mazeDistFromPrimaryEntry[x, y];
                    if (d > bestDist)
                    {
                        bestDist = d;
                        mazeExitCellX = x;
                        mazeExitCellY = y;
                    }
                }

            // ------------------------------
            // 4) Convert maze walls into rectangles
            // ------------------------------
            // Align entry cell center to player screen center (400,225).
            mazeOriginCanvasX = 400 - (mazeEntryCellX + 0.5) * MazeCellSize;
            mazeOriginCanvasY = 225 - (mazeEntryCellY + 0.5) * MazeCellSize;

            // World coords used by your entities are relative to (400,225).
            mazeEntryWorldX = (mazeOriginCanvasX + (mazeEntryCellX + 0.5) * MazeCellSize) - 400;
            mazeEntryWorldY = (mazeOriginCanvasY + (mazeEntryCellY + 0.5) * MazeCellSize) - 225;
            mazeExitWorldX = (mazeOriginCanvasX + (mazeExitCellX + 0.5) * MazeCellSize) - 400;
            mazeExitWorldY = (mazeOriginCanvasY + (mazeExitCellY + 0.5) * MazeCellSize) - 225;
            // Ensure players spawn inside the world border near the maze entry and next to each other
            try
            {
                if (player != null)
                {
                    player.relativeX = mazeEntryWorldX;
                    player.relativeY = mazeEntryWorldY;
                }
            }
            catch { }


            // Resize visual world border to roughly contain the maze.
            // Extra pad ensures generated labels/spawners/path visuals remain inside visual border.
            double borderPad = MazeCellSize;
            worldBorder.Width = MazeCols * MazeCellSize + borderPad;
            worldBorder.Height = MazeRows * MazeCellSize + borderPad;
            Canvas.SetLeft(worldBorder, mazeOriginCanvasX - borderPad / 2);
            Canvas.SetTop(worldBorder, mazeOriginCanvasY - borderPad / 2);

            Brush wallFill = new SolidColorBrush(Color.FromRgb(60, 60, 70));
            Brush wallStroke = new SolidColorBrush(Color.FromRgb(90, 90, 110));
            double wallStrokeThickness = 2.5;

            // Helper lambdas for wall presence at maze boundaries.
            // Vertical wall boundary at bx (0..MazeCols), segment in cell row y (0..MazeRows-1)
            // wall exists if bx==0 or bx==MazeCols (outer boundary), else it is the West wall of cell(bx,y).
            bool VerticalWallExists(int bx, int y)
            {
                if (bx == 0) return true;
                if (bx == MazeCols) return mazeCells[MazeCols - 1, y].East;
                return mazeCells[bx, y].West;
            }

            // Horizontal wall boundary at by (0..MazeRows), segment in cell col x (0..MazeCols-1)
            // wall exists if by==0 or by==MazeRows (outer boundary), else it is the North wall of cell(x,by).
            bool HorizontalWallExists(int x, int by)
            {
                if (by == 0) return true;
                if (by == MazeRows) return mazeCells[x, MazeRows - 1].South;
                return mazeCells[x, by].North;
            }

            // Create merged rectangles for vertical walls
            for (int bx = 0; bx <= MazeCols; bx++)
            {
                int runStart = -1;
                for (int y = 0; y < MazeRows; y++)
                {
                    bool hasWall = VerticalWallExists(bx, y);
                    if (hasWall)
                    {
                        if (runStart == -1) runStart = y;
                    }
                    else
                    {
                        if (runStart != -1)
                        {
                            int runLen = y - runStart;
                            double x = mazeOriginCanvasX + bx * MazeCellSize - MazeWallThickness / 2;
                            double yy = mazeOriginCanvasY + runStart * MazeCellSize;

                            Rectangle r = new Rectangle
                            {
                                Width = MazeWallThickness,
                                Height = runLen * MazeCellSize,
                                Fill = wallFill,
                                Stroke = wallStroke,
                                StrokeThickness = wallStrokeThickness
                            };
                            Canvas.SetLeft(r, x);
                            Canvas.SetTop(r, yy);
                            obstacles.Add(r);
                            GameCanvas.Children.Add(r);

                            runStart = -1;
                        }
                    }
                }

                if (runStart != -1)
                {
                    int runLen = MazeRows - runStart;
                    double x = mazeOriginCanvasX + bx * MazeCellSize - MazeWallThickness / 2;
                    double yy = mazeOriginCanvasY + runStart * MazeCellSize;

                    Rectangle r = new Rectangle
                    {
                        Width = MazeWallThickness,
                        Height = runLen * MazeCellSize,
                        Fill = wallFill,
                        Stroke = wallStroke,
                        StrokeThickness = wallStrokeThickness
                    };
                    Canvas.SetLeft(r, x);
                    Canvas.SetTop(r, yy);
                    obstacles.Add(r);
                    GameCanvas.Children.Add(r);
                }
            }

            // Create merged rectangles for horizontal walls
            for (int by = 0; by <= MazeRows; by++)
            {
                int runStart = -1;
                for (int x = 0; x < MazeCols; x++)
                {
                    bool hasWall = HorizontalWallExists(x, by);
                    if (hasWall)
                    {
                        if (runStart == -1) runStart = x;
                    }
                    else
                    {
                        if (runStart != -1)
                        {
                            int runLen = x - runStart;
                            double xx = mazeOriginCanvasX + runStart * MazeCellSize;
                            double y = mazeOriginCanvasY + by * MazeCellSize - MazeWallThickness / 2;

                            Rectangle r = new Rectangle
                            {
                                Width = runLen * MazeCellSize,
                                Height = MazeWallThickness,
                                Fill = wallFill,
                                Stroke = wallStroke,
                                StrokeThickness = wallStrokeThickness
                            };
                            Canvas.SetLeft(r, xx);
                            Canvas.SetTop(r, y);
                            obstacles.Add(r);
                            GameCanvas.Children.Add(r);

                            runStart = -1;
                        }
                    }
                }

                if (runStart != -1)
                {
                    int runLen = MazeCols - runStart;
                    double xx = mazeOriginCanvasX + runStart * MazeCellSize;
                    double y = mazeOriginCanvasY + by * MazeCellSize - MazeWallThickness / 2;

                    Rectangle r = new Rectangle
                    {
                        Width = runLen * MazeCellSize,
                        Height = MazeWallThickness,
                        Fill = wallFill,
                        Stroke = wallStroke,
                        StrokeThickness = wallStrokeThickness
                    };
                    Canvas.SetLeft(r, xx);
                    Canvas.SetTop(r, y);
                    obstacles.Add(r);
                    GameCanvas.Children.Add(r);
                }
            }

            // ------------------------------
            // 5) Finalize rooms + pick spawner rooms
            // ------------------------------
            foreach (var room in generatedRooms)
            {
                room.CenterCellX = room.X + room.W / 2;
                room.CenterCellY = room.Y + room.H / 2;
                room.CenterCanvasX = mazeOriginCanvasX + (room.CenterCellX + 0.5) * MazeCellSize;
                room.CenterCanvasY = mazeOriginCanvasY + (room.CenterCellY + 0.5) * MazeCellSize;
                room.IsSpawner = false;
            }

            // Sort rooms by distance from entry, pick far rooms for spawners.
            var ordered = generatedRooms
    .Select(r => new { Room = r, D = mazeDistFromPrimaryEntry[r.CenterCellX, r.CenterCellY] })
    .Where(t => t.D >= 0)
    .OrderByDescending(t => t.D)
    .ToList();

            int take = Math.Min(MazeSpawnerRoomCount, ordered.Count);
            for (int i = 0; i < take; i++)
            {
                ordered[i].Room.IsSpawner = true;
                spawnerRooms.Add(ordered[i].Room);
            }
        }

        private void CreateCoordinateGrid()
        {
            // Create thin grey coordinate grid lines aligned with maze cells
            if (mazeCells == null) return;

            // Vertical grid lines
            for (int x = 0; x <= MazeCols; x++)
            {
                double canvasX = mazeOriginCanvasX + x * MazeCellSize;
                Line vline = new Line
                {
                    X1 = canvasX,
                    Y1 = mazeOriginCanvasY,
                    X2 = canvasX,
                    Y2 = mazeOriginCanvasY + MazeRows * MazeCellSize,
                    Stroke = new SolidColorBrush(Color.FromArgb(40, 150, 150, 150)),
                    StrokeThickness = 1
                };
                GameCanvas.Children.Add(vline);
                gridLines.Add(vline);
            }

            // Horizontal grid lines
            for (int y = 0; y <= MazeRows; y++)
            {
                double canvasY = mazeOriginCanvasY + y * MazeCellSize;
                Line hline = new Line
                {
                    X1 = mazeOriginCanvasX,
                    Y1 = canvasY,
                    X2 = mazeOriginCanvasX + MazeCols * MazeCellSize,
                    Y2 = canvasY,
                    Stroke = new SolidColorBrush(Color.FromArgb(40, 150, 150, 150)),
                    StrokeThickness = 1
                };
                GameCanvas.Children.Add(hline);
                gridLines.Add(hline);
            }
        }

        private void CreateSecondFloorLayout()
        {
            double[][] layout = new double[][]
            {
    new double[] { -2400, -2400, 4800, 60 }, new double[] { -2400, 2340, 4800, 60 },
    new double[] { -2400, -2400, 60, 4800 }, new double[] { 2340, -2400, 60, 4800 },
    new double[] { -2000, -2000, 1200, 50 }, new double[] { -2000, -1200, 1200, 50 },
    new double[] { -2000, -2000, 50, 850 }, new double[] { -750, -2000, 50, 850 },
    new double[] { 400, -2000, 1600, 50 }, new double[] { 400, -1200, 1600, 50 },
    new double[] { 400, -2000, 50, 850 }, new double[] { 1950, -2000, 50, 850 },
    new double[] { -2000, -800, 4000, 50 }, new double[] { -2000, 0, 4000, 50 },
    new double[] { -2000, -800, 50, 850 }, new double[] { 1950, -800, 50, 850 },
    new double[] { -500, -600, 600, 400 },
    new double[] { -1800, 400, 1000, 50 }, new double[] { -1800, 1200, 1000, 50 },
    new double[] { -1800, 400, 50, 850 }, new double[] { -750, 400, 50, 850 },
    new double[] { 600, 400, 1400, 50 }, new double[] { 600, 1200, 1400, 50 },
    new double[] { 600, 400, 50, 850 }, new double[] { 1950, 400, 50, 850 },
    new double[] { -2000, 1600, 4000, 50 }, new double[] { -2000, 2200, 4000, 50 },
    new double[] { -2000, 1600, 50, 650 }, new double[] { 1950, 1600, 50, 650 }
            };

            foreach (var wall in layout)
            {
                Rectangle r = new Rectangle
                {
                    Width = wall[2],
                    Height = wall[3],
                    Fill = new SolidColorBrush(Color.FromRgb(80, 50, 90)),
                    Stroke = new SolidColorBrush(Color.FromRgb(120, 80, 130)),
                    StrokeThickness = 3,
                    Visibility = Visibility.Hidden,
                    Effect = new DropShadowEffect
                    {
                        Color = Colors.Purple,
                        BlurRadius = 8,
                        ShadowDepth = 3,
                        Opacity = 0.5
                    }
                };
                Canvas.SetLeft(r, wall[0]);
                Canvas.SetTop(r, wall[1]);
                secondFloorObstacles.Add(r);
                GameCanvas.Children.Add(r);
            }
        }

        private void CreateRoomLabels()
        {
            // Clear any existing labels (first run should be empty, but keep it safe)
            foreach (var oldLabel in roomLabels)
            {
                if (oldLabel.textBlock != null)
                    GameCanvas.Children.Remove(oldLabel.textBlock);
            }
            roomLabels.Clear();

            // Generate one label per maze room region.
            int roomIndex = 1;
            foreach (var room in generatedRooms)
            {
                bool containsEntry = mazeEntryCellX >= room.X && mazeEntryCellX < room.X + room.W &&
                     mazeEntryCellY >= room.Y && mazeEntryCellY < room.Y + room.H;

                bool containsExit = mazeExitCellX >= room.X && mazeExitCellX < room.X + room.W &&
                     mazeExitCellY >= room.Y && mazeExitCellY < room.Y + room.H;

                string name;
                Brush color;

                if (containsEntry)
                {
                    name = "ENTRY";
                    color = Brushes.Cyan;
                }
                else if (containsExit)
                {
                    name = "EXIT";
                    color = Brushes.LimeGreen;
                }
                else if (room.IsSpawner)
                {
                    name = $"SPAWN{roomIndex}";
                    color = Brushes.OrangeRed;
                }
                else
                {
                    name = $"ROOM{roomIndex}";
                    color = Brushes.LightGray;
                }

                roomLabels.Add(new RoomLabel(name, room.CenterCanvasX, room.CenterCanvasY, 0, color));
                roomIndex++;
            }

            foreach (var label in roomLabels)
            {
                label.textBlock = new TextBlock
                {
                    Text = label.name,
                    Foreground = label.color,
                    FontFamily = new FontFamily("Consolas"),
                    FontSize = 14,
                    FontWeight = FontWeights.Bold,
                    Effect = new DropShadowEffect
                    {
                        Color = Colors.Black,
                        BlurRadius = 3,
                        ShadowDepth = 2,
                        Opacity = 0.75
                    }
                };
                // Put the label near the room center (slight offset so it doesn't fully cover the room).
                Canvas.SetLeft(label.textBlock, label.x - 35);
                Canvas.SetTop(label.textBlock, label.y - 10);
                label.textBlock.Visibility = label.floor == currentFloor ? Visibility.Visible : Visibility.Hidden;
                GameCanvas.Children.Add(label.textBlock);
            }
        }

        private void CreatePowerUps() { }

        private void CreateFootprintAtPosition(double worldX, double worldY)
        {
            // Determine tier based on how many footprints exist
            int totalFootprints = footprints.Count;
            int tier = 1 + (totalFootprints % 6); // Cycle through tiers 1-6

            // Convert world coordinates to canvas coordinates
            double canvasX = 400 + worldX;
            double canvasY = 225 + worldY;

            Footprint fp = new Footprint
            {
                id = footprintIdCounter++,
                worldX = worldX,
                worldY = worldY,
                tier = tier,
                creationTime = DateTime.Now.Ticks / 10000000.0,
                lastUpdateTime = DateTime.Now.Ticks / 10000000.0,
                confidence = 1.0, // New footprints have full confidence
                shape = new Rectangle
                {
                    Width = 10,
                    Height = 10,
                    Fill = Brushes.Yellow,
                    Opacity = GetFootprintOpacityForTier(tier)
                }
            };

            // Position footprint on canvas (centered on position)
            Canvas.SetLeft(fp.shape, canvasX - fp.shape.Width / 2);
            Canvas.SetTop(fp.shape, canvasY - fp.shape.Height / 2);
            Canvas.SetZIndex(fp.shape, 10);
            fp.shape.Visibility = footstepsVisible ? Visibility.Visible : Visibility.Hidden;

            footprints.Add(fp);
            GameCanvas.Children.Add(fp.shape);
        }

        private double GetFootprintOpacityForTier(int tier)
        {
            // Tier 1 (newest) = bright, Tier 6 (oldest) = faint
            return 1.0 - ((tier - 1) * 0.15);
        }

        private void UpdateFootprints(double dt)
        {
            double currentTime = DateTime.Now.Ticks / 10000000.0;
            List<Footprint> toRemove = new List<Footprint>();

            foreach (var fp in footprints)
            {
                double ageSeconds = currentTime - fp.creationTime;
                double maxAge = footprintFadeTimes[fp.tier - 1];

                if (ageSeconds > maxAge)
                {
                    toRemove.Add(fp);
                    continue;
                }

                // Update visibility toggle
                fp.shape.Visibility = footstepsVisible ? Visibility.Visible : Visibility.Hidden;

                // Update confidence based on age (exponential decay)
                fp.UpdateConfidence(currentTime);

                // Fade opacity as it ages
                double fadePercent = ageSeconds / maxAge;
                double baseOpacity = GetFootprintOpacityForTier(fp.tier);
                fp.shape.Opacity = baseOpacity * (1.0 - fadePercent);
            }

            // Remove aged footprints
            foreach (var fp in toRemove)
            {
                GameCanvas.Children.Remove(fp.shape);
                footprints.Remove(fp);
            }
        }

        private void ClearFootprints()
        {
            foreach (var fp in footprints)
                GameCanvas.Children.Remove(fp.shape);
            footprints.Clear();
        }

        private void CreateEnemySpawners()
        {
            foreach (var s in enemySpawners)
            {
                if (s.outerCircle != null) GameCanvas.Children.Remove(s.outerCircle);
                if (s.innerCircle != null) GameCanvas.Children.Remove(s.innerCircle);
            }
            enemySpawners.Clear();

            // Place spawners in/around the centers of selected room regions with scatter
            foreach (var room in spawnerRooms)
            {
                double jitterRadius = Math.Min(MazeCellSize * Math.Max(1, Math.Min(room.W, room.H)) * 0.35, MazeCellSize);
                double angle = rnd.NextDouble() * Math.PI * 2;
                double dist = rnd.NextDouble() * jitterRadius;
                double spawnerWorldX = (room.CenterCanvasX + Math.Cos(angle) * dist) - 400;
                double spawnerWorldY = (room.CenterCanvasY + Math.Sin(angle) * dist) - 225;
                EnemySpawner spawner = new EnemySpawner(spawnerWorldX, spawnerWorldY);
                enemySpawners.Add(spawner);
                GameCanvas.Children.Add(spawner.outerCircle);
                GameCanvas.Children.Add(spawner.innerCircle);
            }
            // If desiredSpawnerCount differs from selected spawner rooms, spawn additional spawners randomly
            while (enemySpawners.Count < desiredSpawnerCount)
            {
                var room = spawnerRooms[rnd.Next(spawnerRooms.Count)];
                double jitterRadius = Math.Min(MazeCellSize * Math.Max(1, Math.Min(room.W, room.H)) * 0.35, MazeCellSize);
                double angle = rnd.NextDouble() * Math.PI * 2;
                double dist = rnd.NextDouble() * jitterRadius;
                double spawnerWorldX = (room.CenterCanvasX + Math.Cos(angle) * dist) - 400;
                double spawnerWorldY = (room.CenterCanvasY + Math.Sin(angle) * dist) - 225;
                EnemySpawner spawner = new EnemySpawner(spawnerWorldX, spawnerWorldY);
                enemySpawners.Add(spawner);
                GameCanvas.Children.Add(spawner.outerCircle);
                GameCanvas.Children.Add(spawner.innerCircle);
            }
        }

        private void CreatePortals()
        {
            foreach (var p in portals)
            {
                if (p.shape != null)
                    GameCanvas.Children.Remove(p.shape);
            }
            portals.Clear();

            // Entry/exit are markers only on the single floor.
            // (We intentionally keep linkedPortal = null so nothing auto-teleports.)
            Portal entryPortal = new Portal(mazeEntryWorldX, mazeEntryWorldY, Brushes.Cyan, 0);
            Portal exitPortal = new Portal(mazeExitWorldX, mazeExitWorldY, Brushes.LimeGreen, 0);
            entryPortal.linkedPortal = null;
            exitPortal.linkedPortal = null;

            // Hide exit until violet door unlocked
            exitPortal.shape.Visibility = Visibility.Hidden;

            portals.Add(entryPortal);
            portals.Add(exitPortal);
            GameCanvas.Children.Add(entryPortal.shape);
            GameCanvas.Children.Add(exitPortal.shape);
        }

        private void CreateElevators()
        {
            Elevator elev1 = new Elevator(-500, -300, 0, "Floor 1 → Floor 2");
            elevators.Add(elev1);
            GameCanvas.Children.Add(elev1.shape);
            GameCanvas.Children.Add(elev1.label);

            Elevator elev2 = new Elevator(200, 800, 1, "Floor 2 → Floor 1");
            elevators.Add(elev2);
            GameCanvas.Children.Add(elev2.shape);
            GameCanvas.Children.Add(elev2.label);
            elev2.shape.Visibility = Visibility.Hidden;
            elev2.label.Visibility = Visibility.Hidden;
        }

        private void CreateElevatorDialogue()
        {
            elevatorDialogue = new Border
            {
                Width = 350,
                Height = 150,
                Background = new SolidColorBrush(Color.FromArgb(240, 20, 20, 30)),
                BorderBrush = Brushes.Gold,
                BorderThickness = new Thickness(3),
                CornerRadius = new CornerRadius(10),
                Visibility = Visibility.Hidden,
                Effect = new DropShadowEffect
                {
                    Color = Colors.Black,
                    BlurRadius = 20,
                    ShadowDepth = 5,
                    Opacity = 0.8
                }
            };

            StackPanel panel = new StackPanel { Margin = new Thickness(15) };

            TextBlock titleText = new TextBlock
            {
                Text = "ELEVATOR",
                Foreground = Brushes.Gold,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 18,
                FontWeight = FontWeights.Bold,
                HorizontalAlignment = HorizontalAlignment.Center,
                Margin = new Thickness(0, 0, 0, 10)
            };
            panel.Children.Add(titleText);

            TextBlock questionText = new TextBlock
            {
                Text = "Where would you like to go?",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 14,
                HorizontalAlignment = HorizontalAlignment.Center,
                Margin = new Thickness(0, 0, 0, 15)
            };
            panel.Children.Add(questionText);

            StackPanel buttonPanel = new StackPanel { Orientation = Orientation.Horizontal, HorizontalAlignment = HorizontalAlignment.Center };

            Button upButton = new Button
            {
                Content = "▲ UP",
                Width = 100,
                Height = 35,
                Background = new SolidColorBrush(Color.FromRgb(50, 100, 50)),
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 14,
                FontWeight = FontWeights.Bold,
                BorderBrush = Brushes.LimeGreen,
                BorderThickness = new Thickness(2),
                Margin = new Thickness(5)
            };
            upButton.Click += ElevatorUpButtonClick;
            buttonPanel.Children.Add(upButton);

            Button downButton = new Button
            {
                Content = "▼ DOWN",
                Width = 100,
                Height = 35,
                Background = new SolidColorBrush(Color.FromRgb(100, 50, 50)),
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 14,
                FontWeight = FontWeights.Bold,
                BorderBrush = Brushes.OrangeRed,
                BorderThickness = new Thickness(2),
                Margin = new Thickness(5)
            };
            downButton.Click += ElevatorDownButtonClick;
            buttonPanel.Children.Add(downButton);

            Button cancelButton = new Button
            {
                Content = "✕ CANCEL",
                Width = 100,
                Height = 35,
                Background = new SolidColorBrush(Color.FromRgb(60, 60, 60)),
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 14,
                FontWeight = FontWeights.Bold,
                BorderBrush = Brushes.Gray,
                BorderThickness = new Thickness(2),
                Margin = new Thickness(5)
            };
            cancelButton.Click += ElevatorCancelButtonClick;
            buttonPanel.Children.Add(cancelButton);

            panel.Children.Add(buttonPanel);
            elevatorDialogue.Child = panel;

            OverlayCanvas.Children.Add(elevatorDialogue);
        }

        private void ElevatorUpButtonClick(object sender, RoutedEventArgs e)
        {
            // Single-floor mode: don't switch floors.
            elevatorDialogue.Visibility = Visibility.Hidden;
            elevatorDialogueActive = false;
        }

        private void ElevatorDownButtonClick(object sender, RoutedEventArgs e)
        {
            if (currentFloor == 1)
            {
                currentFloor = 0;
                SwitchFloor(0);
            }
            elevatorDialogue.Visibility = Visibility.Hidden;
            elevatorDialogueActive = false;
        }

        private void ElevatorCancelButtonClick(object sender, RoutedEventArgs e)
        {
            elevatorDialogue.Visibility = Visibility.Hidden;
            elevatorDialogueActive = false;
        }

        private void CreateDialogueBox()
        {
            // Create dialogue message box at bottom of screen (20%-80% X, 0%-15% Y)
            dialogueMessageBox = new Border
            {
                Background = new SolidColorBrush(Color.FromArgb(220, 30, 30, 40)),
                BorderBrush = Brushes.Cyan,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(8),
                Padding = new Thickness(15),
                Visibility = Visibility.Hidden,
                Effect = new DropShadowEffect
                {
                    Color = Colors.Cyan,
                    BlurRadius = 10,
                    ShadowDepth = 0,
                    Opacity = 0.5
                }
            };

            dialogueText = new TextBlock
            {
                Text = "",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 14,
                FontWeight = FontWeights.Bold,
                TextWrapping = TextWrapping.Wrap,
                LineHeight = 18
            };

            dialogueMessageBox.Child = dialogueText;
            OverlayCanvas.Children.Add(dialogueMessageBox);
        }

        private void UpdateDialogueBox()
        {
            if (dialogueMessageBox == null) return;

            // Position dialogue box at normalized screen coordinates: 20%-80% X, 0%-15% Y
            double dlgLeft = OverlayCanvas.ActualWidth * 0.2;
            double dlgWidth = OverlayCanvas.ActualWidth * 0.6;
            double dlgTop = OverlayCanvas.ActualHeight * 0.0;
            double dlgHeight = OverlayCanvas.ActualHeight * 0.15;

            Canvas.SetLeft(dialogueMessageBox, dlgLeft);
            Canvas.SetTop(dialogueMessageBox, dlgTop);
            dialogueMessageBox.Width = dlgWidth;
            dialogueMessageBox.Height = dlgHeight;
        }

        private void CreateProgressBar()
        {
            progressBarBorder = new Border
            {
                Width = 400,
                Height = 30,
                Background = new SolidColorBrush(Color.FromArgb(220, 20, 20, 30)),
                BorderBrush = Brushes.LimeGreen,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(5)
            };

            Grid progressGrid = new Grid();
            progressBarFill = new Rectangle
            {
                Fill = new LinearGradientBrush(Colors.LimeGreen, Colors.Cyan, 45),
                Stroke = Brushes.White,
                StrokeThickness = 1,
                Width = 0
            };
            progressGrid.Children.Add(progressBarFill);

            TextBlock progressText = new TextBlock
            {
                Text = "PROGRESS: 0%",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                HorizontalAlignment = HorizontalAlignment.Center,
                VerticalAlignment = VerticalAlignment.Center
            };
            progressGrid.Children.Add(progressText);

            progressBarBorder.Child = progressGrid;
            OverlayCanvas.Children.Add(progressBarBorder);
            Canvas.SetLeft(progressBarBorder, (OverlayCanvas.ActualWidth - 400) / 2);
            Canvas.SetTop(progressBarBorder, 10);
        }

        private void CreatePathfindingConfirmDialog()
        {
            pathfindingConfirmDialog = new Border
            {
                Width = 450,
                Height = 180,
                Background = new SolidColorBrush(Color.FromArgb(240, 20, 20, 30)),
                BorderBrush = Brushes.LimeGreen,
                BorderThickness = new Thickness(3),
                CornerRadius = new CornerRadius(10),
                Visibility = Visibility.Hidden,
                Effect = new DropShadowEffect
                {
                    Color = Colors.LimeGreen,
                    BlurRadius = 20,
                    ShadowDepth = 5,
                    Opacity = 0.8
                }
            };

            StackPanel panel = new StackPanel { Margin = new Thickness(15), Orientation = Orientation.Vertical };

            TextBlock messageText = new TextBlock
            {
                Text = "CONFIRM PATHWAY?",
                Foreground = Brushes.LimeGreen,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 18,
                FontWeight = FontWeights.Bold,
                HorizontalAlignment = HorizontalAlignment.Center,
                Margin = new Thickness(0, 0, 0, 10)
            };
            panel.Children.Add(messageText);

            TextBlock descText = new TextBlock
            {
                Text = "Click CONFIRM to lock this pathway.",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 13,
                HorizontalAlignment = HorizontalAlignment.Center,
                Margin = new Thickness(0, 0, 0, 15)
            };
            panel.Children.Add(descText);

            StackPanel buttonPanel = new StackPanel { Orientation = Orientation.Horizontal, HorizontalAlignment = HorizontalAlignment.Center };

            Button confirmBtn = new Button
            {
                Content = "CONFIRM",
                Width = 120,
                Height = 36,
                Background = Brushes.LimeGreen,
                Foreground = Brushes.Black,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                Margin = new Thickness(5)
            };
            confirmBtn.Click += (s, e) =>
            {
                pathLocked = true;
                pathfindingConfirmDialog.Visibility = Visibility.Hidden;
            };
            buttonPanel.Children.Add(confirmBtn);

            Button cancelBtn = new Button
            {
                Content = "CANCEL",
                Width = 120,
                Height = 36,
                Background = Brushes.OrangeRed,
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                Margin = new Thickness(5)
            };
            cancelBtn.Click += (s, e) =>
            {
                pathfindingConfirmDialog.Visibility = Visibility.Hidden;
            };
            buttonPanel.Children.Add(cancelBtn);

            panel.Children.Add(buttonPanel);
            pathfindingConfirmDialog.Child = panel;
            OverlayCanvas.Children.Add(pathfindingConfirmDialog);
        }

        private void UpdateProgressBar()
        {
            if (progressBarFill == null || progressBarBorder == null) return;

            double progressPercent = (unlockedKeysCount / 7.0) * 100.0;
            progressPercent = Math.Min(100, Math.Max(0, progressPercent));
            progressBarFill.Width = 396 * (progressPercent / 100.0);
        }

        private void CreateMiniMap()
        {
            // Dynamic scale based on maze size so minimap stays accurate.
            minimapScale = MinimapSize / (MazeCols * MazeCellSize);

            minimapCanvas = new Canvas
            {
                Width = MinimapSize,
                Height = MinimapSize,
                Background = new SolidColorBrush(Color.FromArgb(220, 10, 10, 15)),
                Effect = new DropShadowEffect
                {
                    Color = Colors.Cyan,
                    BlurRadius = 10,
                    ShadowDepth = 0,
                    Opacity = 0.5
                }
            };

            minimapBorder = new Rectangle
            {
                Width = MinimapSize,
                Height = MinimapSize,
                Stroke = Brushes.Cyan,
                StrokeThickness = 2,
                Fill = Brushes.Transparent
            };
            minimapCanvas.Children.Add(minimapBorder);

            DrawMinimapWalls();
            DrawMinimapRoomLabels();

            minimapBlue = new Rectangle { Width = 8, Height = 8, Fill = Brushes.Blue, Stroke = Brushes.White, StrokeThickness = 1 };
            minimapCanvas.Children.Add(minimapBlue);

            minimapGreen = new Rectangle { Width = 8, Height = 8, Fill = Brushes.Green, Stroke = Brushes.White, StrokeThickness = 1 };
            minimapCanvas.Children.Add(minimapGreen);

            OverlayCanvas.Children.Add(minimapCanvas);

            floorLabel = new TextBlock
            {
                Text = "DUNGEON - FLOOR 1",
                Foreground = Brushes.Cyan,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 11,
                FontWeight = FontWeights.Bold
            };
            OverlayCanvas.Children.Add(floorLabel);
        }

        private void CreateEnemyTrackerPanel()
        {
            enemyTrackerPanel = new Border
            {
                Width = 220,
                Height = 200,
                Background = new SolidColorBrush(Color.FromArgb(220, 15, 15, 25)),
                BorderBrush = Brushes.OrangeRed,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(6),
                Padding = new Thickness(8),
                Effect = new DropShadowEffect
                {
                    Color = Colors.Black,
                    BlurRadius = 8,
                    ShadowDepth = 0,
                    Opacity = 0.6
                }
            };

            StackPanel panel = new StackPanel { Orientation = Orientation.Vertical };

            TextBlock title = new TextBlock
            {
                Text = "ENEMY TRACKER",
                Foreground = Brushes.OrangeRed,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                Margin = new Thickness(0, 0, 0, 6)
            };
            panel.Children.Add(title);

            enemyTrackerContent = new StackPanel { Orientation = Orientation.Vertical };
            panel.Children.Add(enemyTrackerContent);

            ScrollViewer scroll = new ScrollViewer
            {
                Content = panel,
                VerticalScrollBarVisibility = ScrollBarVisibility.Auto,
                MaxHeight = 180
            };

            enemyTrackerPanel.Child = scroll;
            OverlayCanvas.Children.Add(enemyTrackerPanel);
        }

        private void DrawMinimapWalls()
        {
            var currentObstacles = currentFloor == 0 ? obstacles : secondFloorObstacles;

            foreach (var line in minimapWalls)
            {
                minimapCanvas.Children.Remove(line);
            }
            minimapWalls.Clear();

            // Draw maze absolute positions so minimap is fixed and aligned
            foreach (var obs in currentObstacles)
            {
                double obsLeft = Canvas.GetLeft(obs);
                double obsTop = Canvas.GetTop(obs);
                double x = (obsLeft - mazeOriginCanvasX) * minimapScale;
                double y = (obsTop - mazeOriginCanvasY) * minimapScale;
                double w = obs.Width * minimapScale;
                double h = obs.Height * minimapScale;

                Line top = new Line { X1 = x, Y1 = y, X2 = x + w, Y2 = y, Stroke = Brushes.Gray, StrokeThickness = 0.5 };
                Line bottom = new Line { X1 = x, Y1 = y + h, X2 = x + w, Y2 = y + h, Stroke = Brushes.Gray, StrokeThickness = 0.5 };
                Line left = new Line { X1 = x, Y1 = y, X2 = x, Y2 = y + h, Stroke = Brushes.Gray, StrokeThickness = 0.5 };
                Line right = new Line { X1 = x + w, Y1 = y, X2 = x + w, Y2 = y + h, Stroke = Brushes.Gray, StrokeThickness = 0.5 };

                minimapCanvas.Children.Add(top);
                minimapCanvas.Children.Add(bottom);
                minimapCanvas.Children.Add(left);
                minimapCanvas.Children.Add(right);

                minimapWalls.Add(top);
                minimapWalls.Add(bottom);
                minimapWalls.Add(left);
                minimapWalls.Add(right);
            }
        }

        private void DrawMinimapRoomLabels()
        {
            // remove all room labels on minimap — only show icons (players/enemies)
            foreach (var label in minimapRoomLabels)
            {
                minimapCanvas.Children.Remove(label);
            }
            minimapRoomLabels.Clear();
        }

        private void CreateEnemies()
        {
            for (int i = 0; i < 8; i++)
            {
                SpawnEnemy();
            }
        }

        private void SpawnEnemy()
        {
            if (enemySpawners.Count == 0) return;

            EnemySpawner spawner = enemySpawners[rnd.Next(enemySpawners.Count)];
            EnemyType type = (EnemyType)rnd.Next(0, 4);
            Brush color = type == EnemyType.Archer ? Brushes.MediumPurple :
               type == EnemyType.Knight ? Brushes.Silver :
               type == EnemyType.Giant ? Brushes.DarkOrange :
               Brushes.Crimson;

            // spawn with slight random offset so not stacked exactly on spawner
            double ox = (rnd.NextDouble() - 0.5) * 20;
            double oy = (rnd.NextDouble() - 0.5) * 20;
            Enemy enemy = new Enemy(color, spawner.screenX + ox, spawner.screenY + oy, $"{type}_{enemies.Count + 1}", type);
            // give each enemy its own search radius (distinct)
            enemy.searchRadius = 240 + rnd.NextDouble() * 560 + enemies.Count * 7 % 200; // varied per enemy

            // Desynchronize search patterns - unique scanPhase and scanDirection for each enemy
            enemy.scanPhase = rnd.NextDouble() * Math.PI * 2;
            enemy.scanDirection = rnd.NextDouble() * Math.PI * 2;

            enemies.Add(enemy);

            GameCanvas.Children.Add(enemy.searchSector);
            GameCanvas.Children.Add(enemy.rect);
            GameCanvas.Children.Add(enemy.healthBackground);
            GameCanvas.Children.Add(enemy.healthBar);

            enemyLastX[enemy] = enemy.relativeX;
            enemyLastY[enemy] = enemy.relativeY;
            enemyStuckCounter[enemy] = 0;

            Rectangle minimapEnemy = new Rectangle { Width = 6, Height = 6, Fill = color, Stroke = Brushes.White, StrokeThickness = 1 };
            minimapCanvas.Children.Add(minimapEnemy);
            minimapEnemies.Add(minimapEnemy);
        }

        // ============================================
        // PART 2 - CONTINUES FROM PART 1
        // ============================================

        private void CreatePlayerHealthDisplay()
        {
            healthDisplayBorder = new Border
            {
                Background = new SolidColorBrush(Color.FromArgb(220, 15, 15, 20)),
                BorderBrush = Brushes.Cyan,
                BorderThickness = new Thickness(2),
                CornerRadius = new CornerRadius(5),
                Padding = new Thickness(12)
            };

            healthDisplayPanel = new StackPanel { Orientation = Orientation.Vertical };
            healthDisplayBorder.Child = healthDisplayPanel;

            Canvas.SetLeft(healthDisplayBorder, 10);
            Canvas.SetTop(healthDisplayBorder, 10);

            OverlayCanvas.Children.Add(healthDisplayBorder);
        }

        private void UpdatePlayerHealthDisplay()
        {
            healthDisplayPanel.Children.Clear();
            AddHealthBarToDisplay("PLAYER", player.health, Brushes.Cyan, Brushes.LightCyan);
        }

        private void AddHealthBarToDisplay(string name, int health, Brush mainColor, Brush lightColor)
        {
            StackPanel playerPanel = new StackPanel { Orientation = Orientation.Vertical, Margin = new Thickness(0, 0, 0, 10) };

            TextBlock nameText = new TextBlock
            {
                Text = name,
                Foreground = lightColor,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 14,
                FontWeight = FontWeights.Bold,
                Margin = new Thickness(0, 0, 0, 3)
            };
            playerPanel.Children.Add(nameText);

            Border healthBg = new Border
            {
                Width = 160,
                Height = 22,
                Background = new SolidColorBrush(Color.FromRgb(30, 30, 30)),
                BorderBrush = mainColor,
                BorderThickness = new Thickness(1),
                CornerRadius = new CornerRadius(3),
                HorizontalAlignment = HorizontalAlignment.Left
            };

            double healthPercent = health / 100.0;
            Rectangle healthFill = new Rectangle
            {
                Width = 156 * healthPercent,
                Height = 18,
                Fill = healthPercent > 0.6 ? Brushes.Green : healthPercent > 0.3 ? Brushes.Yellow : Brushes.Red,
                HorizontalAlignment = HorizontalAlignment.Left,
                Margin = new Thickness(2)
            };

            TextBlock healthText = new TextBlock
            {
                Text = $"{health}/100",
                Foreground = Brushes.White,
                FontFamily = new FontFamily("Consolas"),
                FontSize = 12,
                FontWeight = FontWeights.Bold,
                HorizontalAlignment = HorizontalAlignment.Center,
                VerticalAlignment = VerticalAlignment.Center
            };

            Grid healthGrid = new Grid();
            healthGrid.Children.Add(healthFill);
            healthGrid.Children.Add(healthText);

            healthBg.Child = healthGrid;
            playerPanel.Children.Add(healthBg);

            healthDisplayPanel.Children.Add(playerPanel);
        }

        private void ControlToggleButtonClick(object sender, RoutedEventArgs e)
        {
            // Single player mode: no control toggle needed
        }

        private void TeleportCameraToPlayer(Player p)
        {
            double dx = -p.relativeX;
            double dy = -p.relativeY;

            foreach (var o in obstacles)
            {
                Canvas.SetLeft(o, Canvas.GetLeft(o) + dx);
                Canvas.SetTop(o, Canvas.GetTop(o) + dy);
            }

            foreach (var o in secondFloorObstacles)
            {
                Canvas.SetLeft(o, Canvas.GetLeft(o) + dx);
                Canvas.SetTop(o, Canvas.GetTop(o) + dy);
            }

            foreach (var s in enemySpawners) { s.screenX += dx; s.screenY += dy; }
            foreach (var wp in weaponPickups) { wp.worldX += dx; wp.worldY += dy; }
            foreach (var k in keys) { k.worldX += dx; k.worldY += dy; }
            foreach (var d in lockedDoors) { d.worldX += dx; d.worldY += dy; }
            foreach (var portal in portals) { portal.screenX += dx; portal.screenY += dy; }
            foreach (var elev in elevators) { elev.screenX += dx; elev.screenY += dy; }
            foreach (var label in roomLabels)
            {
                Canvas.SetLeft(label.textBlock, Canvas.GetLeft(label.textBlock) + dx);
                Canvas.SetTop(label.textBlock, Canvas.GetTop(label.textBlock) + dy);
            }

            player.relativeX += dx;
            player.relativeY += dy;

            foreach (var enemy in enemies) { enemy.relativeX += dx; enemy.relativeY += dy; }

            Canvas.SetLeft(worldBorder, Canvas.GetLeft(worldBorder) + dx);
            Canvas.SetTop(worldBorder, Canvas.GetTop(worldBorder) + dy);

            foreach (var proj in projectiles) { proj.screenX += dx; proj.screenY += dy; }
            ShiftPathfindingVisuals(dx, dy);
            ShiftEnemyRouteVisuals(dx, dy);
            mazeOriginCanvasX += dx;
            mazeOriginCanvasY += dy;

            playerWorldX -= dx;
            playerWorldY -= dy;

            p.relativeX = 0;
            p.relativeY = 0;
        }

        private void StartLoop()
        {
            gameLoop = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(16) };
            gameLoop.Tick += GameLoopTick;
            gameLoop.Start();
        }

        private bool CheckCollisionWithObstacles(double screenX, double screenY)
        {
            if (noclipEnabled) return false;

            Rect entityRect = new Rect(screenX - 20, screenY - 20, 40, 40);
            var currentObstacles = currentFloor == 0 ? obstacles : secondFloorObstacles;

            foreach (var obstacle in currentObstacles)
            {
                // Cull obstacles far away from the player hitbox to keep collision fast.
                double obsLeft = Canvas.GetLeft(obstacle);
                if (obsLeft > entityRect.Right + 120 || obsLeft + obstacle.Width < entityRect.Left - 120) continue;

                double obsTop = Canvas.GetTop(obstacle);
                if (obsTop > entityRect.Bottom + 120 || obsTop + obstacle.Height < entityRect.Top - 120) continue;

                Rect obsRect = new Rect(obsLeft, obsTop, obstacle.Width, obstacle.Height);
                if (entityRect.IntersectsWith(obsRect))
                {
                    return true;
                }
            }

            foreach (var door in lockedDoors.Where(d => !d.unlocked))
            {
                Rect doorRect = new Rect(
                 400 + door.worldX - door.shape.Width / 2,
                 225 + door.worldY - door.shape.Height / 2,
                 door.shape.Width,
                 door.shape.Height);
                if (entityRect.IntersectsWith(doorRect)) return true;
            }

            return false;
        }

        private bool CheckProjectileCollisionWithObstacles(double x, double y)
        {
            Rect projRect = new Rect(x - 4, y - 4, 8, 8);
            var currentObstacles = currentFloor == 0 ? obstacles : secondFloorObstacles;

            foreach (var obstacle in currentObstacles)
            {
                // Cull obstacles far away from the projectile hitbox.
                double obsLeft = Canvas.GetLeft(obstacle);
                if (obsLeft > projRect.Right + 60 || obsLeft + obstacle.Width < projRect.Left - 60) continue;

                double obsTop = Canvas.GetTop(obstacle);
                if (obsTop > projRect.Bottom + 60 || obsTop + obstacle.Height < projRect.Top - 60) continue;

                Rect obsRect = new Rect(obsLeft, obsTop, obstacle.Width, obstacle.Height);
                if (projRect.IntersectsWith(obsRect))
                {
                    return true;
                }
            }

            return false;
        }

        private bool HasLineOfSight(double x1, double y1, double x2, double y2)
        {
            double dx = x2 - x1;
            double dy = y2 - y1;
            double dist = Math.Sqrt(dx * dx + dy * dy);

            if (dist < 1) return true;

            int steps = (int)(dist / 10);
            double stepX = dx / steps;
            double stepY = dy / steps;

            for (int i = 0; i <= steps; i++)
            {
                double checkX = x1 + stepX * i;
                double checkY = y1 + stepY * i;

                if (CheckProjectileCollisionWithObstacles(400 + checkX, 225 + checkY))
                {
                    return false;
                }
            }

            return true;
        }

        private void Window_KeyDown(object sender, KeyEventArgs e)
        {
            if (e.Key == Key.W) upPressed = true;
            if (e.Key == Key.S) downPressed = true;
            if (e.Key == Key.A) leftPressed = true;
            if (e.Key == Key.D) rightPressed = true;

            if (e.Key == Key.R && !player.isReloading) StartReload(player);
            if (e.Key == Key.F) ResetZoom();
            if (e.Key == Key.E && !elevatorDialogueActive) CheckElevatorInteraction();
        }

        private void CheckElevatorInteraction()
        {
            foreach (var elevator in elevators.Where(e => e.floor == currentFloor))
            {
                double dist = Math.Sqrt(Math.Pow(elevator.screenX - player.relativeX, 2) +
                     Math.Pow(elevator.screenY - player.relativeY, 2));

                if (dist < 100)
                {
                    currentElevator = elevator;
                    elevatorDialogue.Visibility = Visibility.Visible;
                    elevatorDialogueActive = true;

                    Canvas.SetLeft(elevatorDialogue, (OverlayCanvas.ActualWidth - elevatorDialogue.Width) / 2);
                    Canvas.SetTop(elevatorDialogue, (OverlayCanvas.ActualHeight - elevatorDialogue.Height) / 2);
                    break;
                }
            }
        }

        private void Window_KeyUp(object sender, KeyEventArgs e)
        {
            if (e.Key == Key.W) upPressed = false;
            if (e.Key == Key.S) downPressed = false;
            if (e.Key == Key.A) leftPressed = false;
            if (e.Key == Key.D) rightPressed = false;
        }

        private void Window_MouseMove(object sender, MouseEventArgs e)
        {
            Point currentPos = e.GetPosition(GameCanvas);
            mouseX = currentPos.X;
            mouseY = currentPos.Y;

            if (isPanning && e.LeftButton == MouseButtonState.Pressed)
            {
                System.Windows.Vector delta = currentPos - panLastPoint;
                if (Math.Abs(delta.X) > 0.1 || Math.Abs(delta.Y) > 0.1)
                    hasDraggedPan = true;

                const double panSensitivity = 0.08;
                cameraOffsetX += delta.X * panSensitivity;
                cameraOffsetY += delta.Y * panSensitivity;
                panLastPoint = currentPos;
                ApplyZoom();
            }
        }

        private void Window_MouseDown(object sender, MouseButtonEventArgs e)
        {
            if (e.LeftButton == MouseButtonState.Pressed)
            {
                // Left drag = map pan
                isPanning = true;
                hasDraggedPan = false;
                panLastPoint = e.GetPosition(GameCanvas);
                Mouse.Capture(this);
                shootPressed = false;
            }
            else if (e.RightButton == MouseButtonState.Pressed)
            {
                // Right mouse keeps shooting behavior
                shootPressed = true;
            }
        }

        private void Window_MouseUp(object sender, MouseButtonEventArgs e)
        {
            if (e.LeftButton == MouseButtonState.Released)
            {
                isPanning = false;
                Mouse.Capture(null);
            }

            if (e.RightButton == MouseButtonState.Released)
                shootPressed = false;
        }

        private void Window_MouseWheel(object sender, MouseWheelEventArgs e)
        {
            double zoomDelta = e.Delta > 0 ? ZoomSpeed : -ZoomSpeed;
            double newZoom = zoomLevel + zoomDelta;

            if (newZoom >= MinZoom && newZoom <= MaxZoom)
            {
                double oldZoom = zoomLevel;
                zoomLevel = newZoom;

                double zoomFactor = zoomLevel / oldZoom;
                cameraOffsetX = 400 - (400 - cameraOffsetX) * zoomFactor;
                cameraOffsetY = 225 - (225 - cameraOffsetY) * zoomFactor;

                ApplyZoom();
            }
        }

        private void ApplyZoom()
        {
            TransformGroup transformGroup = new TransformGroup();
            // Scale around player center (400,225) so zoom doesn't drift to a corner.
            transformGroup.Children.Add(new ScaleTransform(zoomLevel, zoomLevel, 400, 225));
            transformGroup.Children.Add(new TranslateTransform(cameraOffsetX, cameraOffsetY));

            GameCanvas.RenderTransform = transformGroup;
            GameCanvas.ClipToBounds = false;

            UpdateUI();
        }

        private void ResetZoom()
        {
            zoomLevel = 1.0;
            cameraOffsetX = 0;
            cameraOffsetY = 0;
            ApplyZoom();
        }

        private void CheckPortalTeleportation()
        {
            foreach (var portal in portals.Where(p => p.floor == currentFloor))
            {
                double dist = Math.Sqrt(Math.Pow(portal.screenX - player.relativeX, 2) +
                      Math.Pow(portal.screenY - player.relativeY, 2));

                if (dist < 40 && portal.linkedPortal != null)
                {
                    double offsetX = portal.linkedPortal.screenX - player.relativeX;
                    double offsetY = portal.linkedPortal.screenY - player.relativeY;

                    foreach (var o in obstacles)
                    {
                        Canvas.SetLeft(o, Canvas.GetLeft(o) + offsetX);
                        Canvas.SetTop(o, Canvas.GetTop(o) + offsetY);
                    }

                    foreach (var o in secondFloorObstacles)
                    {
                        Canvas.SetLeft(o, Canvas.GetLeft(o) + offsetX);
                        Canvas.SetTop(o, Canvas.GetTop(o) + offsetY);
                    }

                    foreach (var s in enemySpawners) { s.screenX += offsetX; s.screenY += offsetY; }
                    foreach (var wp in weaponPickups) { wp.worldX += offsetX; wp.worldY += offsetY; }
                    foreach (var k in keys) { k.worldX += offsetX; k.worldY += offsetY; }
                    foreach (var d in lockedDoors) { d.worldX += offsetX; d.worldY += offsetY; }
                    foreach (var p in portals) { p.screenX += offsetX; p.screenY += offsetY; }
                    foreach (var elev in elevators) { elev.screenX += offsetX; elev.screenY += offsetY; }
                    foreach (var label in roomLabels)
                    {
                        Canvas.SetLeft(label.textBlock, Canvas.GetLeft(label.textBlock) + offsetX);
                        Canvas.SetTop(label.textBlock, Canvas.GetTop(label.textBlock) + offsetY);
                    }

                    player.relativeX += offsetX;
                    player.relativeY += offsetY;

                    foreach (var enemy in enemies) { enemy.relativeX += offsetX; enemy.relativeY += offsetY; }

                    Canvas.SetLeft(worldBorder, Canvas.GetLeft(worldBorder) + offsetX);
                    Canvas.SetTop(worldBorder, Canvas.GetTop(worldBorder) + offsetY);

                    foreach (var proj in projectiles) { proj.screenX += offsetX; proj.screenY += offsetY; }
                    ShiftPathfindingVisuals(offsetX, offsetY);
                    ShiftEnemyRouteVisuals(offsetX, offsetY);
                    mazeOriginCanvasX += offsetX;
                    mazeOriginCanvasY += offsetY;

                    player.relativeX = 0;
                    player.relativeY = 0;
                    break;
                }
            }
        }

        private void SwitchFloor(int floor)
        {
            if (floor == 0)
            {
                foreach (var obs in obstacles) obs.Visibility = Visibility.Visible;
                foreach (var obs in secondFloorObstacles) obs.Visibility = Visibility.Hidden;
                foreach (var portal in portals.Where(p => p.floor == 0)) portal.shape.Visibility = Visibility.Visible;
                foreach (var portal in portals.Where(p => p.floor == 1)) portal.shape.Visibility = Visibility.Hidden;
                foreach (var elev in elevators.Where(e => e.floor == 0)) { elev.shape.Visibility = Visibility.Visible; elev.label.Visibility = Visibility.Visible; }
                foreach (var elev in elevators.Where(e => e.floor == 1)) { elev.shape.Visibility = Visibility.Hidden; elev.label.Visibility = Visibility.Hidden; }
                foreach (var label in roomLabels.Where(l => l.floor == 0)) label.textBlock.Visibility = Visibility.Visible;
                foreach (var label in roomLabels.Where(l => l.floor == 1)) label.textBlock.Visibility = Visibility.Hidden;
            }
            else
            {
                foreach (var obs in obstacles) obs.Visibility = Visibility.Hidden;
                foreach (var obs in secondFloorObstacles) obs.Visibility = Visibility.Visible;
                foreach (var portal in portals.Where(p => p.floor == 1)) portal.shape.Visibility = Visibility.Visible;
                foreach (var portal in portals.Where(p => p.floor == 0)) portal.shape.Visibility = Visibility.Hidden;
                foreach (var elev in elevators.Where(e => e.floor == 1)) { elev.shape.Visibility = Visibility.Visible; elev.label.Visibility = Visibility.Visible; }
                foreach (var elev in elevators.Where(e => e.floor == 0)) { elev.shape.Visibility = Visibility.Hidden; elev.label.Visibility = Visibility.Hidden; }
                foreach (var label in roomLabels.Where(l => l.floor == 1)) label.textBlock.Visibility = Visibility.Visible;
                foreach (var label in roomLabels.Where(l => l.floor == 0)) label.textBlock.Visibility = Visibility.Hidden;
            }

            DrawMinimapWalls();
            DrawMinimapRoomLabels();
        }

        private void GameLoopTick(object sender, EventArgs e)
        {
            double dt = gameLoop.Interval.TotalSeconds;

            if (pathfindingCheatEnabled)
            {
                var currentCell = WorldToCell(player.relativeX, player.relativeY);
                if (currentCell != pfLastStartCell)
                    StartPathfindingCheat();
            }

            if (enemyDijkstraEnabled)
            {
                enemyDijkstraElapsed += dt;
                if (enemyDijkstraElapsed >= 30.0)
                {
                    enemyDijkstraElapsed = 0;
                    RunEnemyDijkstraScan();
                }
            }

            UpdateUI();
            UpdateDiscoveryOverlay();
            UpdateFootprints(dt);
            UpdateEnemyTrackerPanel();
            UpdatePlayerMovement(dt);
            CheckPortalTeleportation();
            UpdateBlueAI(dt);
            UpdateGreenAI(dt);
            UpdateEnemyAI(dt);
            UpdateProjectiles(dt);
            UpdateEnemySpawners(dt);
            UpdatePortals(dt);
            UpdateElevators(dt);
            UpdateAim();
            UpdateObjectiveArrow();
            HandlePlayerShooting(dt);
            UpdateReloadTimers(dt);
            HandleEnemyShooting(dt);
            UpdateHealthBars();
            UpdatePlayerHealthDisplay();
            CheckCollisions();
            UpdateMiniMap();
            UpdatePlayerPositions();
            UpdateWeaponPickups();
            UpdateKeysAndLockedDoors();
            UpdateEnemyDistanceOverlays();
            UpdateDeadEnemies(dt);
            UpdateRoomLabels();
        }

        private void UpdateEnemyTrackerPanel()
        {
            if (enemyTrackerPanel == null || enemyTrackerContent == null) return;

            enemyTrackerContent.Children.Clear();

            if (enemies.Count == 0)
            {
                TextBlock noEnemies = new TextBlock
                {
                    Text = "No enemies detected",
                    Foreground = Brushes.Gray,
                    FontFamily = new FontFamily("Consolas"),
                    FontSize = 11,
                    Margin = new Thickness(5)
                };
                enemyTrackerContent.Children.Add(noEnemies);
                return;
            }

            foreach (var enemy in enemies.Where(e => e.health > 0 && !e.isDead))
            {
                EnemyState state = DetermineEnemyState(enemy);
                string stateText = state == EnemyState.Following ? "▶ Following" :
                         state == EnemyState.Circling ? "⊙ Circling" : "◎ Scouting";
                Brush stateColor = state == EnemyState.Following ? Brushes.Red :
                         state == EnemyState.Circling ? Brushes.Orange : Brushes.Yellow;

                StackPanel enemyRow = new StackPanel { Orientation = Orientation.Horizontal, Margin = new Thickness(3) };

                TextBlock icon = new TextBlock
                {
                    Text = "● ",
                    Foreground = enemy.isSuspicious ? Brushes.Red : enemy.rect.Fill,
                    FontSize = 10,
                    Margin = new Thickness(0, 0, 3, 0)
                };

                TextBlock info = new TextBlock
                {
                    Text = $"{enemy.type} {stateText}",
                    Foreground = stateColor,
                    FontFamily = new FontFamily("Consolas"),
                    FontSize = 11,
                    FontWeight = FontWeights.Bold
                };

                enemyRow.Children.Add(icon);
                enemyRow.Children.Add(info);
                enemyTrackerContent.Children.Add(enemyRow);
            }
        }

        private enum EnemyState { Scouting, Circling, Following }

        private EnemyState DetermineEnemyState(Enemy enemy)
        {
            // If enemy is actively pursuing player
            if (enemy.alertTimer > 0)
                return EnemyState.Following;

            // Check distance to player
            double distToPlayer = Math.Sqrt(Math.Pow(enemy.relativeX - player.relativeX, 2) +
                      Math.Pow(enemy.relativeY - player.relativeY, 2));

            // If suspicious (detected footprints), circling
            if (enemy.isSuspicious)
                return EnemyState.Circling;

            // If nearby, probably circling
            if (distToPlayer < 400)
                return EnemyState.Circling;

            // Otherwise scouting
            return EnemyState.Scouting;
        }

        private void UpdateDiscoveryOverlay()
        {
            if (discoveredFlashOverlay == null || discoveredMessage == null) return;
            if (discoveredFlashTicks > 0)
            {
                discoveredFlashTicks--;
                discoveredFlashOverlay.Visibility = Visibility.Visible;
                discoveredMessage.Visibility = Visibility.Visible;
                discoveredFlashOverlay.Width = OverlayCanvas.ActualWidth;
                discoveredFlashOverlay.Height = OverlayCanvas.ActualHeight;
                byte a = (byte)(40 + 40 * Math.Abs(Math.Sin(discoveredFlashTicks * 0.25)));
                discoveredFlashOverlay.Background = new SolidColorBrush(Color.FromArgb(a, 255, 0, 0));
                Canvas.SetLeft(discoveredFlashOverlay, 0);
                Canvas.SetTop(discoveredFlashOverlay, 0);
                Canvas.SetLeft(discoveredMessage, (OverlayCanvas.ActualWidth - 520) / 2);
                Canvas.SetTop(discoveredMessage, 40);
            }
            else
            {
                discoveredFlashOverlay.Visibility = Visibility.Hidden;
                discoveredMessage.Visibility = Visibility.Hidden;
            }
        }

        private void UpdateUI()
        {
            TimeSpan t = DateTime.Now - startTime;
            TimerText.Text = $"Time {t.Minutes:D2}:{t.Seconds:D2} | Zoom: {zoomLevel:F1}x | Press E near elevator";

            string statusText = player.isReloading ? "Reloading..." : $"Ammo {player.currentAmmo}/{player.maxAmmo} | HP: {player.health}";

            List<string> activePowerups = new List<string>();
            if (player.speedBoostActive) activePowerups.Add($"SPEED ({player.speedBoostTimer:F0}s)");
            if (player.rapidFireActive) activePowerups.Add($"RAPID ({player.rapidFireTimer:F0}s)");
            if (player.shieldActive) activePowerups.Add($"SHIELD ({player.shieldTimer:F0}s)");
            if (player.damageBoostActive) activePowerups.Add($"DAMAGE ({player.damageBoostTimer:F0}s)");

            if (activePowerups.Count > 0) statusText += " | " + string.Join(" | ", activePowerups);

            AmmoText.Text = statusText;
            UpdateDialogueBox();

            // Position enemy tracker panel at bottom center
            if (enemyTrackerPanel != null)
            {
                double trackerX = (OverlayCanvas.ActualWidth - enemyTrackerPanel.Width) / 2;
                double trackerY = OverlayCanvas.ActualHeight - enemyTrackerPanel.Height - 10;
                Canvas.SetLeft(enemyTrackerPanel, Math.Max(0, trackerX));
                Canvas.SetTop(enemyTrackerPanel, Math.Max(0, trackerY));
            }
        }

        private void UpdateRoomLabels()
        {
            foreach (var label in roomLabels)
            {
                double screenX = 400 + Canvas.GetLeft(label.textBlock) + playerWorldX;
                double screenY = 225 + Canvas.GetTop(label.textBlock) + playerWorldY;

                Canvas.SetLeft(label.textBlock, screenX - 400 - playerWorldX);
                Canvas.SetTop(label.textBlock, screenY - 225 - playerWorldY);
            }
        }

        private void UpdatePlayerMovement(double dt)
        {
            if (elevatorDialogueActive) return;

            double dx = 0, dy = 0;

            if (upPressed) dy -= 1;
            if (downPressed) dy += 1;
            if (leftPressed) dx -= 1;
            if (rightPressed) dx += 1;

            if (dx != 0 || dy != 0)
            {
                double len = Math.Sqrt(dx * dx + dy * dy);
                dx /= len;
                dy /= len;
            }

            double currentMoveSpeed = BaseMoveSpeed * moveSpeedMultiplier * (player.speedBoostActive ? 1.5 : 1.0);
            double effectiveSpeed = currentMoveSpeed / Math.Max(1, zoomLevel);

            // Generate footprints as player walks (time-based: every second)
            // Footprints follow directly behind player, naturally adjusting to speed
            double currentTime = DateTime.Now.Ticks / 10000000.0;
            if (currentTime - lastFootprintTime >= 1.0 && (dx != 0 || dy != 0))
            {
                CreateFootprintAtPosition(playerWorldX, playerWorldY);
                lastFootprintTime = currentTime;
            }

            foreach (var o in obstacles)
            {
                Canvas.SetLeft(o, Canvas.GetLeft(o) - dx * effectiveSpeed);
                Canvas.SetTop(o, Canvas.GetTop(o) - dy * effectiveSpeed);
            }

            foreach (var o in secondFloorObstacles)
            {
                Canvas.SetLeft(o, Canvas.GetLeft(o) - dx * effectiveSpeed);
                Canvas.SetTop(o, Canvas.GetTop(o) - dy * effectiveSpeed);
            }

            // Shift footprints with world movement
            foreach (var fp in footprints)
            {
                Canvas.SetLeft(fp.shape, Canvas.GetLeft(fp.shape) - dx * effectiveSpeed);
                Canvas.SetTop(fp.shape, Canvas.GetTop(fp.shape) - dy * effectiveSpeed);
            }

            // Shift room visual borders with world movement
            foreach (var rv in roomVisuals)
            {
                Canvas.SetLeft(rv, Canvas.GetLeft(rv) - dx * effectiveSpeed);
                Canvas.SetTop(rv, Canvas.GetTop(rv) - dy * effectiveSpeed);
            }

            foreach (var s in enemySpawners) { s.screenX -= dx * effectiveSpeed; s.screenY -= dy * effectiveSpeed; }
            foreach (var wp in weaponPickups) { wp.worldX -= dx * effectiveSpeed; wp.worldY -= dy * effectiveSpeed; }
            foreach (var k in keys) { k.worldX -= dx * effectiveSpeed; k.worldY -= dy * effectiveSpeed; }
            foreach (var d in lockedDoors) { d.worldX -= dx * effectiveSpeed; d.worldY -= dy * effectiveSpeed; }
            foreach (var portal in portals) { portal.screenX -= dx * effectiveSpeed; portal.screenY -= dy * effectiveSpeed; }
            foreach (var elev in elevators) { elev.screenX -= dx * effectiveSpeed; elev.screenY -= dy * effectiveSpeed; }
            foreach (var label in roomLabels)
            {
                Canvas.SetLeft(label.textBlock, Canvas.GetLeft(label.textBlock) - dx * effectiveSpeed);
                Canvas.SetTop(label.textBlock, Canvas.GetTop(label.textBlock) - dy * effectiveSpeed);
            }

            if (CheckCollisionWithObstacles(400, 225))
            {
                foreach (var o in obstacles)
                {
                    Canvas.SetLeft(o, Canvas.GetLeft(o) + dx * effectiveSpeed);
                    Canvas.SetTop(o, Canvas.GetTop(o) + dy * effectiveSpeed);
                }

                foreach (var o in secondFloorObstacles)
                {
                    Canvas.SetLeft(o, Canvas.GetLeft(o) + dx * effectiveSpeed);
                    Canvas.SetTop(o, Canvas.GetTop(o) + dy * effectiveSpeed);
                }

                // Reverse footprint shift on collision
                foreach (var fp in footprints)
                {
                    Canvas.SetLeft(fp.shape, Canvas.GetLeft(fp.shape) + dx * effectiveSpeed);
                    Canvas.SetTop(fp.shape, Canvas.GetTop(fp.shape) + dy * effectiveSpeed);
                }

                // Reverse room visual shift on collision
                foreach (var rv in roomVisuals)
                {
                    Canvas.SetLeft(rv, Canvas.GetLeft(rv) + dx * effectiveSpeed);
                    Canvas.SetTop(rv, Canvas.GetTop(rv) + dy * effectiveSpeed);
                }

                foreach (var s in enemySpawners) { s.screenX += dx * effectiveSpeed; s.screenY += dy * effectiveSpeed; }
                foreach (var wp in weaponPickups) { wp.worldX += dx * effectiveSpeed; wp.worldY += dy * effectiveSpeed; }
                foreach (var k in keys) { k.worldX += dx * effectiveSpeed; k.worldY += dy * effectiveSpeed; }
                foreach (var d in lockedDoors) { d.worldX += dx * effectiveSpeed; d.worldY += dy * effectiveSpeed; }
                foreach (var portal in portals) { portal.screenX += dx * effectiveSpeed; portal.screenY += dy * effectiveSpeed; }
                foreach (var elev in elevators) { elev.screenX += dx * effectiveSpeed; elev.screenY += dy * effectiveSpeed; }
                foreach (var label in roomLabels)
                {
                    Canvas.SetLeft(label.textBlock, Canvas.GetLeft(label.textBlock) + dx * effectiveSpeed);
                    Canvas.SetTop(label.textBlock, Canvas.GetTop(label.textBlock) + dy * effectiveSpeed);
                }
            }
            else
            {
                playerWorldX += dx * effectiveSpeed;
                playerWorldY += dy * effectiveSpeed;

                player.relativeX -= dx * effectiveSpeed;
                player.relativeY -= dy * effectiveSpeed;

                foreach (var enemy in enemies) { enemy.relativeX -= dx * effectiveSpeed; enemy.relativeY -= dy * effectiveSpeed; }

                Canvas.SetLeft(worldBorder, Canvas.GetLeft(worldBorder) - dx * effectiveSpeed);
                Canvas.SetTop(worldBorder, Canvas.GetTop(worldBorder) - dy * effectiveSpeed);

                foreach (var proj in projectiles) { proj.screenX -= dx * effectiveSpeed; proj.screenY -= dy * effectiveSpeed; }
                ShiftPathfindingVisuals(-dx * effectiveSpeed, -dy * effectiveSpeed);
                ShiftEnemyRouteVisuals(-dx * effectiveSpeed, -dy * effectiveSpeed);
                mazeOriginCanvasX -= dx * effectiveSpeed;
                mazeOriginCanvasY -= dy * effectiveSpeed;
            }

            player.relativeX = 0;
            player.relativeY = 0;
        }

        private void UpdateGreenAI(double dt) { }

        private void UpdateBlueAI(double dt) { }

        private void MoveEntityTowardsTarget(Player player, double targetX, double targetY)
        {
            double dx = targetX - player.relativeX;
            double dy = targetY - player.relativeY;
            double dist = Math.Sqrt(dx * dx + dy * dy);

            if (dist < 1) return;

            dx /= dist;
            dy /= dist;

            double[][] moveAttempts = new double[][]
            {
    new double[] { dx, dy },
    new double[] { dx * 0.7 + dy * 0.7, dy * 0.7 - dx * 0.7 },
    new double[] { dx * 0.7 - dy * 0.7, dy * 0.7 + dx * 0.7 },
    new double[] { -dy, dx },
    new double[] { dy, -dx }
            };

            foreach (var attempt in moveAttempts)
            {
                double testX = player.relativeX + attempt[0] * enemySpeed;
                double testY = player.relativeY + attempt[1] * enemySpeed;

                if (!CheckCollisionWithObstacles(400 + testX, 225 + testY))
                {
                    player.relativeX = testX;
                    player.relativeY = testY;
                    return;
                }
            }
        }

        private void MoveEnemyTowardsTargetWithBuffer(Enemy enemy, double targetX, double targetY)
        {
            double dx = targetX - enemy.relativeX;
            double dy = targetY - enemy.relativeY;
            double dist = Math.Sqrt(dx * dx + dy * dy);

            if (dist < 1) return;

            dx /= dist;
            dy /= dist;

            double cornerBuffer = 50;

            double[][] moveAttempts = new double[][]
            {
    new double[] { dx, dy },
    new double[] { dx * 0.85 + dy * 0.52, dy * 0.85 - dx * 0.52 },
    new double[] { dx * 0.85 - dy * 0.52, dy * 0.85 + dx * 0.52 },
    new double[] { dx * 0.7 + dy * 0.7, dy * 0.7 - dx * 0.7 },
    new double[] { dx * 0.7 - dy * 0.7, dy * 0.7 + dx * 0.7 },
    new double[] { -dy, dx },
    new double[] { dy, -dx }
            };

            foreach (var attempt in moveAttempts)
            {
                double testX = enemy.relativeX + attempt[0] * enemySpeed;
                double testY = enemy.relativeY + attempt[1] * enemySpeed;

                bool safeMove = true;
                for (double checkDist = 0; checkDist <= cornerBuffer; checkDist += 10)
                {
                    double checkX = enemy.relativeX + attempt[0] * checkDist;
                    double checkY = enemy.relativeY + attempt[1] * checkDist;

                    if (CheckCollisionWithObstacles(400 + checkX, 225 + checkY))
                    {
                        safeMove = false;
                        break;
                    }
                }

                if (safeMove && !CheckCollisionWithObstacles(400 + testX, 225 + testY))
                {
                    double move = enemy.type == EnemyType.Giant ? enemySpeed * 0.6 :
                       enemy.type == EnemyType.Archer ? enemySpeed * 1.1 : enemySpeed;
                    enemy.relativeX += attempt[0] * move;
                    enemy.relativeY += attempt[1] * move;
                    return;
                }
            }
        }

        private void UpdateEnemyAI(double dt)
        {
            UpdateEnemySearchSectors(dt);

            List<Player> players = new List<Player> { player };

            foreach (var enemy in enemies.Where(e => e.health > 0).ToList())
            {
                UpdateSingleEnemy(enemy, players, dt);
                DetectFootprints(enemy);
            }
        }

        private void DetectFootprints(Enemy enemy)
        {
            const double FootprintDetectionRadius = 60;
            bool foundNewFootprints = false;

            foreach (var footprint in footprints)
            {
                double dist = Math.Sqrt(Math.Pow(enemy.relativeX - footprint.worldX, 2) + Math.Pow(enemy.relativeY - footprint.worldY, 2));
                if (dist < FootprintDetectionRadius && !enemy.trackedFootprints.Any(f => f.id == footprint.id))
                {
                    enemy.trackedFootprints.Add(footprint);
                    foundNewFootprints = true;
                }
            }

            if (foundNewFootprints && !enemy.isSuspicious)
            {
                enemy.isSuspicious = true;
                enemy.suspiciousTimer = 8.0; // seconds to keep suspicion state
                enemy.rect.Stroke = Brushes.Red;
                enemy.rect.StrokeThickness = 4;

                // Alert nearby enemies
                foreach (var otherEnemy in enemies.Where(e => e.health > 0 && e != enemy))
                {
                    double distToAlly = Math.Sqrt(Math.Pow(otherEnemy.relativeX - enemy.relativeX, 2) + Math.Pow(otherEnemy.relativeY - enemy.relativeY, 2));
                    if (distToAlly < 300 && !otherEnemy.isSuspicious)
                    {
                        otherEnemy.isSuspicious = true;
                        otherEnemy.suspiciousTimer = 5.0;
                        otherEnemy.rect.Stroke = Brushes.OrangeRed;
                        otherEnemy.rect.StrokeThickness = 3;
                    }
                }

                // Suspicion detected - enemies alert nearby allies
                // (visual feedback handled in tracker panel)
            }

            // Update suspicion timer
            if (enemy.isSuspicious)
            {
                enemy.rect.Stroke = Brushes.Red;
                enemy.rect.StrokeThickness = 4;
            }
        }

        private void UpdateEnemySearchSectors(double dt)
        {
            Player[] players = { player };
            bool discovered = false;

            foreach (var enemy in enemies.Where(e => e.health > 0 && !e.isDead))
            {
                enemy.scanPhase += dt * 1.8;
                enemy.scanDirection += dt * 0.7;
                double spanDeg = 95 + 65 * Math.Sin(enemy.scanPhase); // keep angles same
                double half = spanDeg * Math.PI / 360.0;
                double dir = enemy.scanDirection;
                double radius = Math.Max(120, enemy.searchRadius); // per-enemy radius

                double ex = 400 + enemy.relativeX;
                double ey = 225 + enemy.relativeY;

                Point c = new Point(ex, ey);
                Point l = new Point(ex + Math.Cos(dir - half) * radius, ey + Math.Sin(dir - half) * radius);
                Point r = new Point(ex + Math.Cos(dir + half) * radius, ey + Math.Sin(dir + half) * radius);

                enemy.searchSector.Points = new PointCollection { c, l, r };

                bool seesPlayer = false;
                foreach (var p in players.Where(p => p.health > 0))
                {
                    double px = 400 + p.relativeX;
                    double py = 225 + p.relativeY;
                    double vx = px - ex, vy = py - ey;
                    double d = Math.Sqrt(vx * vx + vy * vy);
                    if (d > radius || d < 0.1) continue;
                    double ang = Math.Atan2(vy, vx);
                    double diff = Math.Abs(Math.Atan2(Math.Sin(ang - dir), Math.Cos(ang - dir)));
                    if (diff <= half)
                    {
                        seesPlayer = true;
                        discovered = true;
                        break;
                    }
                }

                if (seesPlayer)
                {
                    enemy.searchSector.Fill = new SolidColorBrush(Color.FromArgb(55, 255, 0, 0));
                    enemy.searchSector.Stroke = new SolidColorBrush(Color.FromArgb(80, 255, 60, 60));
                }
                else
                {
                    enemy.searchSector.Fill = new SolidColorBrush(Color.FromArgb(55, 180, 180, 180));
                    enemy.searchSector.Stroke = new SolidColorBrush(Color.FromArgb(80, 150, 150, 150));
                }
            }

            if (discovered)
            {
                discoveredFlashTicks = Math.Max(discoveredFlashTicks, 120);
                foreach (var enemy in enemies.Where(e => e.health > 0 && !e.isDead))
                    enemy.alertTimer = Math.Max(enemy.alertTimer, 6.0);
            }
        }

        private void UpdateSingleEnemy(Enemy enemy, List<Player> players, double dt)
        {
            if (enemy.health <= 0) return;
            enemy.alertTimer -= dt;
            if (enemy.alertTimer < 0) enemy.alertTimer = 0;

            // Update suspicion timer
            if (enemy.isSuspicious)
            {
                enemy.suspiciousTimer -= dt;
                if (enemy.suspiciousTimer <= 0)
                {
                    enemy.isSuspicious = false;
                    enemy.suspiciousTimer = 0;
                    enemy.rect.Stroke = Brushes.Black;
                    enemy.rect.StrokeThickness = 2;
                    enemy.trackedFootprints.Clear();
                }
            }

            double distMoved = Math.Sqrt(Math.Pow(enemy.relativeX - enemyLastX[enemy], 2) + Math.Pow(enemy.relativeY - enemyLastY[enemy], 2));
            if (distMoved < 0.5)
            {
                enemyStuckCounter[enemy]++;
                if (enemyStuckCounter[enemy] > 20)
                {
                    double randomAngle = rnd.NextDouble() * Math.PI * 2;
                    enemy.relativeX += Math.Cos(randomAngle) * 60;
                    enemy.relativeY += Math.Sin(randomAngle) * 60;
                    enemyStuckCounter[enemy] = 0;
                }
            }
            else
            {
                enemyStuckCounter[enemy] = 0;
            }

            enemyLastX[enemy] = enemy.relativeX;
            enemyLastY[enemy] = enemy.relativeY;

            // Confidence-based footprint pursuit
            if (enemy.isSuspicious && enemy.trackedFootprints.Count > 0)
            {
                Footprint targetFootprint = enemy.SelectBestFootprint();
                if (targetFootprint != null)
                {
                    if (targetFootprint.confidence > 0.7)
                    {
                        // High confidence: Direct pursuit at full speed
                        double distToFootprint = Math.Sqrt(Math.Pow(enemy.relativeX - targetFootprint.worldX, 2) + Math.Pow(enemy.relativeY - targetFootprint.worldY, 2));
                        if (distToFootprint > 20)
                        {
                            MoveEnemyTowardsTargetWithBuffer(enemy, targetFootprint.worldX, targetFootprint.worldY);
                        }
                        else
                        {
                            // Reached this footprint, clear it and look for next
                            enemy.trackedFootprints.RemoveAll(f => f.id == targetFootprint.id);
                        }
                    }
                    else if (targetFootprint.confidence >= 0.3)
                    {
                        // Medium confidence: Cautious investigation at reduced speed
                        double distToFootprint = Math.Sqrt(Math.Pow(enemy.relativeX - targetFootprint.worldX, 2) + Math.Pow(enemy.relativeY - targetFootprint.worldY, 2));
                        if (distToFootprint > 20)
                        {
                            // Slower movement (~50% speed) toward footprint
                            double dx = targetFootprint.worldX - enemy.relativeX;
                            double dy = targetFootprint.worldY - enemy.relativeY;
                            double dist = Math.Sqrt(dx * dx + dy * dy);
                            if (dist > 1)
                            {
                                dx /= dist;
                                dy /= dist;
                                double cautiosSpeed = enemySpeed * 0.5;
                                double testX = enemy.relativeX + dx * cautiosSpeed;
                                double testY = enemy.relativeY + dy * cautiosSpeed;
                                if (!CheckCollisionWithObstacles(400 + testX, 225 + testY))
                                {
                                    enemy.relativeX = testX;
                                    enemy.relativeY = testY;
                                }
                            }
                        }
                        else
                        {
                            // Reached footprint, remove it
                            enemy.trackedFootprints.RemoveAll(f => f.id == targetFootprint.id);
                        }
                    }
                    // else: confidence < 0.3, ignore footprint entirely
                }
            }

            Player nearestPlayer = players
             .Where(p => p.health > 0 && (enemy.alertTimer > 0 || HasLineOfSight(enemy.relativeX, enemy.relativeY, p.relativeX, p.relativeY)))
             .OrderBy(p => Math.Sqrt(Math.Pow(enemy.relativeX - p.relativeX, 2) + Math.Pow(enemy.relativeY - p.relativeY, 2)))
             .FirstOrDefault();

            if (nearestPlayer != null)
            {
                double minDist = Math.Sqrt(Math.Pow(enemy.relativeX - nearestPlayer.relativeX, 2) + Math.Pow(enemy.relativeY - nearestPlayer.relativeY, 2));

                if (minDist > EnemyMinDistance)
                {
                    MoveEnemyTowardsTargetWithBuffer(enemy, nearestPlayer.relativeX, nearestPlayer.relativeY);
                }
            }

            if (enemy.alertTimer > 0 && !enemy.isSuspicious) enemy.rect.Stroke = Brushes.Red;
        }

        private void UpdateAim()
        {
            double cx = 400 + player.relativeX;
            double cy = 225 + player.relativeY;

            Canvas.SetLeft(player.aimCircle, cx - player.aimCircle.Width / 2);
            Canvas.SetTop(player.aimCircle, cy - player.aimCircle.Height / 2);

            double angle = Math.Atan2(mouseY - cy, mouseX - cx);
            double r = player.aimCircle.Width / 2;

            Canvas.SetLeft(player.aimTriangle, cx + Math.Cos(angle) * r);
            Canvas.SetTop(player.aimTriangle, cy + Math.Sin(angle) * r);

            player.aimTriangle.RenderTransform = new RotateTransform(angle * 180 / Math.PI + 90);

            player.aimCircle.Visibility = Visibility.Visible;
            player.aimTriangle.Visibility = Visibility.Visible;
        }

        private void UpdatePowerUps(double dt) { }

        private void UpdateEnemySpawners(double dt)
        {
            foreach (var spawner in enemySpawners)
            {
                double screenX = 400 + spawner.screenX;
                double screenY = 225 + spawner.screenY;

                Canvas.SetLeft(spawner.outerCircle, screenX - spawner.size / 2);
                Canvas.SetTop(spawner.outerCircle, screenY - spawner.size / 2);
                Canvas.SetLeft(spawner.innerCircle, screenX - spawner.size / 4);
                Canvas.SetTop(spawner.innerCircle, screenY - spawner.size / 4);

                spawner.pulseTimer += dt * 2;
                double pulse = Math.Sin(spawner.pulseTimer) * 0.5 + 0.5;

                spawner.outerCircle.Opacity = 0.3 + pulse * 0.4;
                spawner.innerCircle.Opacity = 0.5 + pulse * 0.5;
            }
        }

        private void UpdatePortals(double dt)
        {
            foreach (var portal in portals)
            {
                double screenX = 400 + portal.screenX;
                double screenY = 225 + portal.screenY;

                Canvas.SetLeft(portal.shape, screenX - portal.size / 2);
                Canvas.SetTop(portal.shape, screenY - portal.size / 2);
            }
        }

        private void UpdateElevators(double dt)
        {
            foreach (var elevator in elevators)
            {
                double screenX = 400 + elevator.screenX;
                double screenY = 225 + elevator.screenY;

                Canvas.SetLeft(elevator.shape, screenX - elevator.width / 2);
                Canvas.SetTop(elevator.shape, screenY - elevator.height / 2);

                Canvas.SetLeft(elevator.label, screenX - 60);
                Canvas.SetTop(elevator.label, screenY - 12);
            }
        }

        private void UpdateProjectiles(double dt)
        {
            List<Projectile> toRemove = new List<Projectile>();

            foreach (var proj in projectiles)
            {
                proj.screenX += proj.vx;
                proj.screenY += proj.vy;

                if (CheckProjectileCollisionWithObstacles(proj.screenX, proj.screenY))
                {
                    toRemove.Add(proj);
                    continue;
                }

                Canvas.SetLeft(proj.shape, proj.screenX - proj.shape.Width / 2);
                Canvas.SetTop(proj.shape, proj.screenY - proj.shape.Height / 2);

                double distFromCenter = Math.Sqrt(Math.Pow(proj.screenX - 400, 2) + Math.Pow(proj.screenY - 225, 2));
                if (distFromCenter > 3000)
                    toRemove.Add(proj);
            }

            foreach (var proj in toRemove)
            {
                GameCanvas.Children.Remove(proj.shape);
                projectiles.Remove(proj);
            }
        }

        private void HandlePlayerShooting(double dt)
        {
            if (player.fireCooldown > 0) player.fireCooldown -= dt;

            if (shootPressed && player.fireCooldown <= 0 && player.currentAmmo > 0 && !player.isReloading)
            {
                ShootProjectileFromPlayer(player, mouseX, mouseY);
            }
        }

        private void ShootProjectileFromPlayer(Player player, double targetX, double targetY)
        {
            double playerScreenX = 400 + player.relativeX;
            double playerScreenY = 225 + player.relativeY;

            double dx = targetX - playerScreenX;
            double dy = targetY - playerScreenY;
            double distance = Math.Sqrt(dx * dx + dy * dy);

            if (distance > 0)
            {
                dx /= distance;
                dy /= distance;
            }
            else
            {
                dx = 1;
                dy = 0;
            }

            double startX = playerScreenX + dx * 25;
            double startY = playerScreenY + dy * 25;

            Brush color = Brushes.Yellow;

            Projectile proj = new Projectile(startX, startY, dx * ProjectileSpeed, dy * ProjectileSpeed, color, player.name);
            GameCanvas.Children.Add(proj.shape);
            projectiles.Add(proj);

            player.currentAmmo--;
            player.fireCooldown = 0.6 * (player.rapidFireActive ? 0.4 : 1.0);

            if (player.currentAmmo <= 0) StartReload(player);
        }

        private void HandleEnemyShooting(double dt)
        {
            foreach (var enemy in enemies.Where(e => e.health > 0))
            {
                enemy.attackTimer -= dt;
                if (enemy.attackTimer > 0) continue;

                Player target = enemy.alertTimer > 0 ? player : GetNearestAlivePlayerWithLOS(enemy);
                if (target == null) continue;

                double dist = Math.Sqrt(Math.Pow(enemy.relativeX - target.relativeX, 2) + Math.Pow(enemy.relativeY - target.relativeY, 2));

                if (enemy.type == EnemyType.Archer && dist < 1200)
                {
                    ShootEnemyProjectile(enemy, target, Brushes.MediumPurple);
                    enemy.attackTimer = 0.9;
                }
                else if (enemy.type == EnemyType.Knight && dist < 110)
                {
                    target.health -= 25;
                    if (target.health < 0) target.health = 0;
                    enemy.attackTimer = 1.1;
                }
                else if (enemy.type == EnemyType.Giant && dist < 700)
                {
                    ShootEnemyProjectile(enemy, target, Brushes.DarkOrange);
                    enemy.attackTimer = 1.8;
                }
                else if (enemy.type == EnemyType.Basic && dist < 800)
                {
                    ShootEnemyProjectile(enemy, target, Brushes.OrangeRed);
                    enemy.attackTimer = EnemyShootInterval;
                }
            }
        }

        private Player GetNearestAlivePlayerWithLOS(Enemy enemy)
        {
            return (player.health > 0 && HasLineOfSight(enemy.relativeX, enemy.relativeY, player.relativeX, player.relativeY)) ? player : null;
        }

        private void ShootEnemyProjectile(Enemy enemy, Player target, Brush color)
        {
            double enemyScreenX = 400 + enemy.relativeX;
            double enemyScreenY = 225 + enemy.relativeY;

            double targetScreenX = 400 + target.relativeX;
            double targetScreenY = 225 + target.relativeY;

            double dx = targetScreenX - enemyScreenX;
            double dy = targetScreenY - enemyScreenY;
            double distance = Math.Sqrt(dx * dx + dy * dy);

            if (distance > 0)
            {
                dx /= distance;
                dy /= distance;
            }

            double startX = enemyScreenX + dx * 25;
            double startY = enemyScreenY + dy * 25;

            Projectile proj = new Projectile(startX, startY, dx * ProjectileSpeed, dy * ProjectileSpeed, color, enemy.name);
            GameCanvas.Children.Add(proj.shape);
            projectiles.Add(proj);
        }

        private void UpdateDeadEnemies(double dt)
        {
            List<Enemy> toRemove = new List<Enemy>();

            foreach (var enemy in enemies.Where(e => e.isDead).ToList())
            {
                enemy.deathTimer += dt;

                double alpha = Math.Max(0, 1 - (enemy.deathTimer / 2.0));
                byte alphaValue = (byte)(alpha * 255);

                enemy.rect.Fill = new SolidColorBrush(Color.FromArgb(alphaValue, 100, 100, 100));
                enemy.rect.Stroke = new SolidColorBrush(Color.FromArgb(alphaValue, 100, 100, 100));

                if (enemy.deathTimer >= 2.0)
                {
                    toRemove.Add(enemy);
                }
            }

            foreach (var enemy in toRemove)
            {
                GameCanvas.Children.Remove(enemy.rect);
                GameCanvas.Children.Remove(enemy.searchSector);
                GameCanvas.Children.Remove(enemy.healthBackground);
                GameCanvas.Children.Remove(enemy.healthBar);

                int index = enemies.IndexOf(enemy);
                if (index >= 0 && index < minimapEnemies.Count)
                {
                    minimapCanvas.Children.Remove(minimapEnemies[index]);
                    minimapEnemies.RemoveAt(index);
                }

                enemies.Remove(enemy);
                enemyLastX.Remove(enemy);
                enemyLastY.Remove(enemy);
                enemyStuckCounter.Remove(enemy);

                SpawnEnemy();
            }
        }

        private void CheckCollisions()
        {
            List<Projectile> toRemove = new List<Projectile>();

            foreach (var proj in projectiles)
            {
                Rect projRect = new Rect(proj.screenX - 4, proj.screenY - 4, 8, 8);

                if (proj.owner == "Player")
                {
                    int damage = player.damageBoostActive ? 35 : 20;

                    foreach (var enemy in enemies.Where(e => e.health > 0).ToList())
                    {
                        double eScreenX = 400 + enemy.relativeX;
                        double eScreenY = 225 + enemy.relativeY;
                        Rect enemyRect = new Rect(
                         eScreenX - enemy.rect.Width / 2,
                         eScreenY - enemy.rect.Height / 2,
                         enemy.rect.Width,
                         enemy.rect.Height);

                        if (projRect.IntersectsWith(enemyRect))
                        {
                            enemy.health -= damage;
                            if (enemy.health <= 0)
                            {
                                enemy.health = 0;
                                enemy.isDead = true;
                                enemy.deathTimer = 0;
                            }
                            toRemove.Add(proj);

                            enemy.rect.Stroke = Brushes.White;
                            FlashEnemyBorder(enemy, (Brush)enemy.rect.Stroke);
                            break;
                        }
                    }
                }
                else
                {
                    if (player.health > 0)
                    {
                        double playerScreenX = 400 + player.relativeX;
                        double playerScreenY = 225 + player.relativeY;
                        Rect playerRect = new Rect(playerScreenX - 20, playerScreenY - 20, 40, 40);

                        if (projRect.IntersectsWith(playerRect))
                        {
                            HitPlayer(player, proj);
                            toRemove.Add(proj);
                        }
                    }
                }
            }

            foreach (var proj in toRemove)
            {
                GameCanvas.Children.Remove(proj.shape);
                projectiles.Remove(proj);
            }

            if (player.health <= 0)
            {
                player.rect.Stroke = Brushes.Gray;
                player.rect.Fill = new SolidColorBrush(Color.FromArgb(100, 100, 100, 100));
            }
        }

        private void HitPlayer(Player player, Projectile proj)
        {
            if (!player.shieldActive)
            {
                int damage = proj.owner.Contains("Giant") ? 35 :
                   proj.owner.Contains("Archer") ? 18 :
                   proj.owner.Contains("Knight") ? 25 : 20;
                player.health -= damage;
                if (player.health < 0) player.health = 0;
            }

            player.rect.Stroke = Brushes.White;
            Brush originalColor = player.shieldActive ? Brushes.Cyan : Brushes.Cyan;
            FlashPlayerBorder(player, originalColor);
        }

        private void FlashPlayerBorder(Player player, Brush originalColor)
        {
            DispatcherTimer flashTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(80) };
            flashTimer.Tick += (s, e) =>
            {
                player.rect.Stroke = originalColor;
                flashTimer.Stop();
            };
            flashTimer.Start();
        }

        private void FlashEnemyBorder(Enemy enemy, Brush originalColor)
        {
            DispatcherTimer flashTimer = new DispatcherTimer { Interval = TimeSpan.FromMilliseconds(80) };
            flashTimer.Tick += (s, e) =>
            {
                enemy.rect.Stroke = originalColor;
                flashTimer.Stop();
            };
            flashTimer.Start();
        }

        private void UpdateHealthBars()
        {
            UpdatePlayerHealthBar(player);

            foreach (var enemy in enemies)
            {
                UpdateEnemyHealthBar(enemy);
            }
        }

        private void UpdatePlayerHealthBar(Player p)
        {
            double screenX = 400 + p.relativeX;
            double screenY = 225 + p.relativeY;

            double healthPercent = (double)p.health / 100;
            p.healthBar.Width = 40 * healthPercent;

            if (p.health > 60)
                p.healthBar.Fill = Brushes.Green;
            else if (p.health > 30)
                p.healthBar.Fill = Brushes.Yellow;
            else
                p.healthBar.Fill = Brushes.Red;

            Canvas.SetLeft(p.healthBackground, screenX - 22);
            Canvas.SetTop(p.healthBackground, screenY - 35);
            Canvas.SetLeft(p.healthBar, screenX - 20);
            Canvas.SetTop(p.healthBar, screenY - 33);
        }

        private void UpdateEnemyHealthBar(Enemy enemy)
        {
            double screenX = 400 + enemy.relativeX;
            double screenY = 225 + enemy.relativeY;

            double healthPercent = (double)enemy.health / 100;
            enemy.healthBar.Width = 40 * healthPercent / zoomLevel;
            enemy.healthBackground.Width = 44 / zoomLevel;
            enemy.healthBackground.Height = 6 / zoomLevel;

            if (enemy.health > 60)
                enemy.healthBar.Fill = Brushes.Red;
            else if (enemy.health > 30)
                enemy.healthBar.Fill = Brushes.Orange;
            else
                enemy.healthBar.Fill = Brushes.DarkRed;

            Canvas.SetLeft(enemy.healthBackground, screenX - 22 / zoomLevel);
            Canvas.SetTop(enemy.healthBackground, screenY - 35 / zoomLevel);
            Canvas.SetLeft(enemy.healthBar, screenX - 20 / zoomLevel);
            Canvas.SetTop(enemy.healthBar, screenY - 33 / zoomLevel);
        }

        private void UpdatePlayerPositions()
        {
            double playerScreenX = 400 + player.relativeX;
            double playerScreenY = 225 + player.relativeY;
            Canvas.SetLeft(player.rect, playerScreenX - 20);
            Canvas.SetTop(player.rect, playerScreenY - 20);

            foreach (var enemy in enemies)
            {
                double eScreenX = 400 + enemy.relativeX;
                double eScreenY = 225 + enemy.relativeY;
                Canvas.SetLeft(enemy.rect, eScreenX - enemy.rect.Width / 2);
                Canvas.SetTop(enemy.rect, eScreenY - enemy.rect.Height / 2);
            }
        }

        private void UpdateMiniMap()
        {
            // Refresh minimap geometry periodically so walls/labels follow world motion.
            minimapRefreshTicker++;
            if (minimapRefreshTicker >= 6)
            {
                minimapRefreshTicker = 0;
                DrawMinimapWalls();
                DrawMinimapRoomLabels();
            }

            double miniLeft = Math.Max(10, OverlayCanvas.ActualWidth - MinimapSize - 14);
            Canvas.SetLeft(minimapCanvas, miniLeft);
            Canvas.SetTop(minimapCanvas, 10);

            Canvas.SetLeft(floorLabel, miniLeft);
            Canvas.SetTop(floorLabel, 10 + MinimapSize + 5);
            floorLabel.Text = currentFloor == 0 ? "DUNGEON - FLOOR 1" : "DUNGEON - FLOOR 2";

            // Map absolute canvas/world coordinates into minimap area
            // Single Player
            double playerCanvasX = 400 + player.relativeX;
            double playerCanvasY = 225 + player.relativeY;
            double playerX = (playerCanvasX - mazeOriginCanvasX) * minimapScale;
            double playerY = (playerCanvasY - mazeOriginCanvasY) * minimapScale;
            minimapBlue.Visibility = Visibility.Visible;
            Canvas.SetLeft(minimapBlue, playerX - 4);
            Canvas.SetTop(minimapBlue, playerY - 4);

            // Use green marker for second player spot (now empty, but keep for consistency)
            minimapGreen.Visibility = Visibility.Hidden;

            for (int i = 0; i < Math.Min(enemies.Count, minimapEnemies.Count); i++)
            {
                Enemy enemy = enemies[i];
                Rectangle marker = minimapEnemies[i];

                double enemyCanvasX = 400 + enemy.relativeX;
                double enemyCanvasY = 225 + enemy.relativeY;
                double enemyX = (enemyCanvasX - mazeOriginCanvasX) * minimapScale;
                double enemyY = (enemyCanvasY - mazeOriginCanvasY) * minimapScale;

                if (enemy.health > 0 && !enemy.isDead)
                {
                    marker.Visibility = Visibility.Visible;
                    marker.Fill = enemy.isSuspicious ? Brushes.Red : marker.Fill;
                    Canvas.SetLeft(marker, enemyX - 3);
                    Canvas.SetTop(marker, enemyY - 3);
                }
                else
                {
                    marker.Visibility = Visibility.Hidden;
                }
            }

            // remove any minimap text labels
            foreach (var tb in minimapRoomLabels) if (minimapCanvas.Children.Contains(tb)) minimapCanvas.Children.Remove(tb);
            minimapRoomLabels.Clear();
        }

        private void StartReload(Player player)
        {
            player.isReloading = true;
            player.reloadTimer = 0;
        }

        private void UpdateReloadTimers(double dt)
        {
            player.UpdateReload(dt);
        }
    }

    // ============================================
    // HELPER CLASSES
    // ============================================

    public class Player
    {
        public string name;
        public Rectangle rect;
        public Ellipse aimCircle;
        public Polygon aimTriangle;
        public Rectangle healthBar, healthBackground;
        public int health = 100;
        public double relativeX, relativeY;
        public int maxAmmo = 6, currentAmmo = 6;
        public bool isReloading = false;
        public double fireCooldown = 0, reloadTimer = 0;
        public const double ReloadTime = 2.0;
        public bool speedBoostActive = false, rapidFireActive = false, shieldActive = false, damageBoostActive = false;
        public double speedBoostTimer = 0, rapidFireTimer = 0, shieldTimer = 0, damageBoostTimer = 0;

        public Player(Brush color, Brush aimColor, double x, double y, string name)
        {
            this.name = name;
            this.relativeX = x;
            this.relativeY = y;
            rect = new Rectangle { Width = 40, Height = 40, Stroke = color, StrokeThickness = 2 };
            aimCircle = new Ellipse { Width = 70, Height = 70, Stroke = aimColor, StrokeThickness = 1 };
            aimTriangle = new Polygon { Fill = aimColor, Points = new PointCollection { new Point(0, -10), new Point(6, 10), new Point(-6, 10) } };
            healthBackground = new Rectangle { Width = 44, Height = 6, Fill = Brushes.DarkGray, Stroke = Brushes.Black, StrokeThickness = 1 };
            healthBar = new Rectangle { Width = 40, Height = 4, Fill = Brushes.Green, StrokeThickness = 0 };
        }

        public void UpdatePowerUps(double dt)
        {
            if (speedBoostActive) { speedBoostTimer -= dt; if (speedBoostTimer <= 0) { speedBoostActive = false; speedBoostTimer = 0; } }
            if (rapidFireActive) { rapidFireTimer -= dt; if (rapidFireTimer <= 0) { rapidFireActive = false; rapidFireTimer = 0; } }
            if (shieldActive) { shieldTimer -= dt; if (shieldTimer <= 0) { shieldActive = false; shieldTimer = 0; rect.Stroke = name == "Blue" ? Brushes.Blue : Brushes.Green; rect.StrokeThickness = 2; } }
            if (damageBoostActive) { damageBoostTimer -= dt; if (damageBoostTimer <= 0) { damageBoostActive = false; damageBoostTimer = 0; } }
        }

        public void ActivatePowerUp(PowerUpType type)
        {
            switch (type)
            {
                case PowerUpType.SpeedBoost: speedBoostActive = true; speedBoostTimer = 10.0; break;
                case PowerUpType.RapidFire: rapidFireActive = true; rapidFireTimer = 10.0; break;
                case PowerUpType.Shield: shieldActive = true; shieldTimer = 8.0; rect.Stroke = Brushes.Cyan; rect.StrokeThickness = 3; break;
                case PowerUpType.DamageBoost: damageBoostActive = true; damageBoostTimer = 10.0; break;
            }
        }

        public void UpdateReload(double dt)
        {
            if (isReloading)
            {
                reloadTimer += dt;
                if (reloadTimer >= ReloadTime) { isReloading = false; reloadTimer = 0; currentAmmo = maxAmmo; }
            }
        }
    }

    public enum EnemyType { Basic, Archer, Knight, Giant }
    public enum WeaponType { Grenade, Minigun, Rifle }

    public class WeaponPickup
    {
        public WeaponType type;
        public double worldX, worldY;
        public Rectangle shape;
        public TextBlock label;
    }

    public class Enemy
    {
        public string name;
        public Rectangle rect, healthBar, healthBackground;
        public int health = 100;
        public double relativeX, relativeY;
        public bool isDead = false;
        public double deathTimer = 0;
        public EnemyType type = EnemyType.Basic;
        public double attackTimer = 0;
        public Polygon searchSector;
        public double scanPhase = 0;
        public double scanDirection = 0;
        public double alertTimer = 0;
        public double searchRadius = 220;
        public bool isSuspicious = false;
        public double suspiciousTimer = 0;
        public List<Footprint> trackedFootprints = new List<Footprint>();
        private const double FootprintDetectionRadius = 50;

        public Enemy(Brush color, double x, double y, string name, EnemyType type)
        {
            this.name = name;
            this.relativeX = x;
            this.relativeY = y;
            this.type = type;

            double size = type == EnemyType.Giant ? 64 : type == EnemyType.Knight ? 46 : 40;
            if (type == EnemyType.Giant) health = 180;
            if (type == EnemyType.Knight) health = 130;
            if (type == EnemyType.Archer) health = 90;

            rect = new Rectangle { Width = size, Height = size, Stroke = color, StrokeThickness = 2 };
            healthBackground = new Rectangle { Width = 44, Height = 6, Fill = Brushes.DarkGray, Stroke = Brushes.Black, StrokeThickness = 1 };
            healthBar = new Rectangle { Width = 40, Height = 4, Fill = color, StrokeThickness = 0 };
            searchSector = new Polygon
            {
                Fill = new SolidColorBrush(Color.FromArgb(55, 180, 180, 180)),
                Stroke = new SolidColorBrush(Color.FromArgb(80, 150, 150, 150)),
                StrokeThickness = 1
            };
        }

        /// <summary>Selects the best footprint to pursue based on highest confidence value</summary>
        public Footprint SelectBestFootprint()
        {
            // Find highest-confidence tracked footprint that still has meaningful confidence (>= 0.3)
            var bestFootprint = trackedFootprints
        .Where(f => f.confidence >= 0.3)
        .OrderByDescending(f => f.confidence)
        .FirstOrDefault();
            return bestFootprint;
        }
    }

    public class Projectile
    {
        public Rectangle shape;
        public double screenX, screenY, vx, vy;
        public string owner;

        public Projectile(double px, double py, double vx, double vy, Brush color, string owner)
        {
            this.screenX = px; this.screenY = py; this.vx = vx; this.vy = vy; this.owner = owner;
            shape = new Rectangle { Width = 8, Height = 8, Fill = color };
            Canvas.SetLeft(shape, screenX - 4);
            Canvas.SetTop(shape, screenY - 4);
        }
    }

    public enum PowerUpType { SpeedBoost, RapidFire, Shield, DamageBoost }

    public sealed class Footprint
    {
        // Static fade times referenced by all footprints (tiers 1-6)
        private static double[] FadeTimes = { 6, 10, 14, 18, 22, 30 };

        public int id;
        public double worldX, worldY;
        public Rectangle shape;
        public int tier; // 1-6 (1=newest, 6=oldest/faintest)
        public double creationTime;
        public double lastUpdateTime;
        public double confidence; // 0.0 to 1.0, decays over time

        /// <summary>Updates confidence based on age (exponential decay)</summary>
        public void UpdateConfidence(double currentTime)
        {
            double ageSeconds = currentTime - creationTime;
            double maxAge = FadeTimes[tier - 1];

            // Exponential decay: confidence = e^(-3 * ageSeconds / maxAge)
            // At maxAge, confidence ≈ 0.05 (nearly expired)
            confidence = Math.Exp(-3.0 * ageSeconds / maxAge);
            confidence = Math.Max(0.0, Math.Min(1.0, confidence)); // Clamp to [0, 1]
        }
    }

    public class PowerUp
    {
        public PowerUpType type;
        public Shape shape;
        public double screenX, screenY, size = 25;
        public Rectangle descriptionBackground;
        public TextBlock descriptionText;

        public PowerUp(PowerUpType type, double x, double y)
        {
            this.type = type; this.screenX = x; this.screenY = y;

            switch (type)
            {
                case PowerUpType.SpeedBoost:
                    shape = new Polygon { Fill = Brushes.LimeGreen, Stroke = Brushes.White, StrokeThickness = 2, Points = new PointCollection { new Point(0, -size / 2), new Point(size / 2, size / 2), new Point(-size / 2, size / 2) } };
                    shape.Effect = new DropShadowEffect { Color = Colors.LimeGreen, BlurRadius = 10, ShadowDepth = 0, Opacity = 0.8 };
                    CreateDescription("Speed +50%", Brushes.LimeGreen);
                    break;
                case PowerUpType.RapidFire:
                    shape = new Ellipse { Width = size, Height = size, Fill = Brushes.Orange, Stroke = Brushes.White, StrokeThickness = 2 };
                    shape.Effect = new DropShadowEffect { Color = Colors.Orange, BlurRadius = 10, ShadowDepth = 0, Opacity = 0.8 };
                    CreateDescription("Rapid Fire", Brushes.Orange);
                    break;
                case PowerUpType.Shield:
                    shape = new Polygon { Fill = Brushes.Cyan, Stroke = Brushes.White, StrokeThickness = 2, Points = new PointCollection { new Point(size / 2, 0), new Point(size / 2, size / 3), new Point(0, size / 2), new Point(-size / 2, size / 3), new Point(-size / 2, 0), new Point(0, -size / 2) } };
                    shape.Effect = new DropShadowEffect { Color = Colors.Cyan, BlurRadius = 10, ShadowDepth = 0, Opacity = 0.8 };
                    CreateDescription("Shield 8s", Brushes.Cyan);
                    break;
                case PowerUpType.DamageBoost:
                    shape = new Polygon { Fill = Brushes.Red, Stroke = Brushes.White, StrokeThickness = 2, Points = new PointCollection { new Point(0, -size / 2), new Point(size / 2, 0), new Point(0, size / 2), new Point(-size / 2, 0) } };
                    shape.Effect = new DropShadowEffect { Color = Colors.Red, BlurRadius = 10, ShadowDepth = 0, Opacity = 0.8 };
                    CreateDescription("Damage +75%", Brushes.Red);
                    break;
            }
        }

        private void CreateDescription(string text, Brush color)
        {
            descriptionBackground = new Rectangle { Width = 100, Height = 20, Fill = new SolidColorBrush(Color.FromArgb(200, 0, 0, 0)), Stroke = color, StrokeThickness = 1, Visibility = Visibility.Hidden };
            descriptionText = new TextBlock { Text = text, Foreground = Brushes.White, FontFamily = new FontFamily("Consolas"), FontSize = 10, FontWeight = FontWeights.Bold, Visibility = Visibility.Hidden };
        }
    }

    public class EnemySpawner
    {
        public double screenX, screenY, size = 60;
        public Ellipse outerCircle, innerCircle;
        public double pulseTimer = 0;

        public EnemySpawner(double x, double y)
        {
            this.screenX = x; this.screenY = y;
            outerCircle = new Ellipse { Width = size, Height = size, Fill = new SolidColorBrush(Color.FromArgb(100, 255, 0, 0)), Stroke = Brushes.Red, StrokeThickness = 2, Opacity = 0.5 };
            innerCircle = new Ellipse { Width = size / 2, Height = size / 2, Fill = new SolidColorBrush(Color.FromArgb(150, 255, 100, 100)), Stroke = Brushes.OrangeRed, StrokeThickness = 1, Opacity = 0.7 };
        }
    }

    public class Portal
    {
        public Ellipse shape;
        public double screenX, screenY, size = 60;
        public Portal linkedPortal;
        public Brush color;
        public int floor;

        public Portal(double x, double y, Brush color, int floor)
        {
            this.screenX = x; this.screenY = y; this.color = color; this.floor = floor;
            shape = new Ellipse
            {
                Width = size,
                Height = size,
                Fill = new SolidColorBrush(Color.FromArgb(150, ((SolidColorBrush)color).Color.R, ((SolidColorBrush)color).Color.G, ((SolidColorBrush)color).Color.B)),
                Stroke = color,
                StrokeThickness = 4,
                Effect = new DropShadowEffect { Color = ((SolidColorBrush)color).Color, BlurRadius = 20, ShadowDepth = 0, Opacity = 0.8 }
            };
        }
    }

    public class Elevator
    {
        public Rectangle shape;
        public double screenX, screenY, width = 100, height = 120;
        public int floor;
        public TextBlock label;
        public string description;

        public Elevator(double x, double y, int floor, string desc)
        {
            this.screenX = x; this.screenY = y; this.floor = floor; this.description = desc;
            shape = new Rectangle
            {
                Width = width,
                Height = height,
                Fill = new SolidColorBrush(Color.FromArgb(180, 100, 100, 80)),
                Stroke = Brushes.Gold,
                StrokeThickness = 3,
                Effect = new DropShadowEffect { Color = Colors.Gold, BlurRadius = 15, ShadowDepth = 0, Opacity = 0.6 }
            };
            label = new TextBlock { Text = "ELEVATOR", Foreground = Brushes.Gold, FontFamily = new FontFamily("Consolas"), FontSize = 12, FontWeight = FontWeights.Bold };
        }
    }

    public class RoomLabel
    {
        public string name;
        public double x, y;
        public int floor;
        public Brush color;
        public TextBlock textBlock;

        public RoomLabel(string name, double x, double y, int floor, Brush color)
        {
            this.name = name; this.x = x; this.y = y; this.floor = floor; this.color = color;
        }
    }
}
